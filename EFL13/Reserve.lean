module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import EFL13.Gram
@[expose] public section

/-!
# De rangreserve via een niet-negatieve kernvector

Claude Fable 5.2, privé. Uit `outputs/rangreserve-per-component/BEWIJS.md`, zonder Perron–Frobenius.

Twee disjuncte delen `T` en `R` van een lineaire familie, waarbij elke lijn van `T` elke lijn van `R` snijdt
(dus `T` is een vereniging van componenten van de disjunctiegraaf). Stel dat de vorm van `T` ergens negatief is.

* `rest_grens`: voor elke `u` is `(∑_T v)^2 * vorm R u ≥ - vorm T v * (∑_R u)^2`. Neem de combinatie met
  coëfficiëntensom nul en gebruik dat de Gram-vorm niet negatief is.
* `rest_positief`: dezelfde grens met `∑_R |u|`. De vorm daalt niet als men `u` door `|u|` vervangt; een
  kernvector van het restblok zou dus een niet-negatieve kernvector geven, met positieve coëfficiëntensom.
* `onafhankelijk`: de incidentierijen van `R` samen met een deel `Q` van `T` waarop de vorm positief definiet
  is, zijn lineair onafhankelijk.
* `rangreserve`: `|R| + |Q| ≤ n` voor een paarsgewijs snijdende `Q ⊆ T`; `graadreserve`: `|R| + d_T(x) ≤ n`.
-/

namespace Rangreserve

open Finset EFLResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem vorm_congr {A : Finset (Finset V)} {c c' : Finset V → ℚ} (h : ∀ a ∈ A, c a = c' a) :
    vorm A c = vorm A c' := by
  unfold vorm
  congr 1
  · exact Finset.sum_congr rfl (fun a ha => by rw [h a ha])
  · apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    rw [h a ha, h b hb]

omit [Fintype V] in
theorem vorm_smul (A : Finset (Finset V)) (t : ℚ) (c : Finset V → ℚ) :
    vorm A (fun a => t * c a) = t ^ 2 * vorm A c := by
  unfold vorm
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    ring
  · apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    split_ifs
    · ring
    · simp

omit [Fintype V] in
/-- Zonder disjuncte paren tussen `A` en `B` is de vorm van de vereniging de som van de vormen. -/
theorem vorm_union {A B : Finset (Finset V)} (hAB : Disjoint A B)
    (hkruis : ∀ a ∈ A, ∀ b ∈ B, ¬ Disjoint a b) (c : Finset V → ℚ) :
    vorm (A ∪ B) c = vorm A c + vorm B c := by
  unfold vorm
  have h1 : ∀ a ∈ A, ∑ b ∈ B, (if a ≠ b ∧ Disjoint a b then c a * c b else 0) = 0 := by
    intro a ha
    apply Finset.sum_eq_zero
    intro b hb
    rw [ite_eq_right (fun h => hkruis a ha b hb h.2)]
  have h2 : ∀ a ∈ B, ∑ b ∈ A, (if a ≠ b ∧ Disjoint a b then c a * c b else 0) = 0 := by
    intro a ha
    apply Finset.sum_eq_zero
    intro b hb
    rw [ite_eq_right (fun h => hkruis b hb a ha h.2.symm)]
  rw [Finset.sum_union hAB, Finset.sum_union hAB,
    Finset.sum_congr rfl (fun a ha => by rw [Finset.sum_union hAB, h1 a ha, add_zero] :
      ∀ a ∈ A, ∑ b ∈ A ∪ B, (if a ≠ b ∧ Disjoint a b then c a * c b else 0) =
        ∑ b ∈ A, (if a ≠ b ∧ Disjoint a b then c a * c b else 0)),
    Finset.sum_congr rfl (fun a ha => by rw [Finset.sum_union hAB, h2 a ha, zero_add] :
      ∀ a ∈ B, ∑ b ∈ A ∪ B, (if a ≠ b ∧ Disjoint a b then c a * c b else 0) =
        ∑ b ∈ B, (if a ≠ b ∧ Disjoint a b then c a * c b else 0))]
  ring

omit [Fintype V] in
/-- De vorm daalt niet als men de coëfficiënten door hun absolute waarden vervangt. -/
theorem vorm_abs_le (A : Finset (Finset V)) (c : Finset V → ℚ) :
    vorm A (fun a => |c a|) ≤ vorm A c := by
  unfold vorm
  have h1 : ∑ a ∈ A, ((a.card : ℚ) - 1) * |c a| ^ 2 = ∑ a ∈ A, ((a.card : ℚ) - 1) * c a ^ 2 :=
    Finset.sum_congr rfl (fun a _ => by
      rcases le_total 0 (c a) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, neg_sq])
  have h2 : ∑ a ∈ A, ∑ b ∈ A, (if a ≠ b ∧ Disjoint a b then c a * c b else 0) ≤
      ∑ a ∈ A, ∑ b ∈ A, (if a ≠ b ∧ Disjoint a b then |c a| * |c b| else 0) := by
    apply Finset.sum_le_sum
    intro a _
    apply Finset.sum_le_sum
    intro b _
    split_ifs
    · rcases le_total 0 (c a) with ha | ha
      · rw [abs_of_nonneg ha]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) ha
      · rw [abs_of_nonpos ha, neg_mul, ← mul_neg]
        exact mul_le_mul_of_nonpos_left (neg_le.mpr (neg_le_abs _)) ha
    · exact le_refl _
  rw [h1]
  linarith

section Reserve

variable {T R : Finset (Finset V)}

/-- De grens voor het restblok, zonder deling. -/
theorem rest_grens (lin : LinearOn (T ∪ R)) (hTR : Disjoint T R)
    (hkruis : ∀ a ∈ T, ∀ b ∈ R, ¬ Disjoint a b) (v : Finset V → ℚ) (hv : vorm T v < 0) :
    0 < (∑ a ∈ T, v a) ^ 2 ∧
      ∀ u : Finset V → ℚ, - vorm T v * (∑ b ∈ R, u b) ^ 2 ≤ (∑ a ∈ T, v a) ^ 2 * vorm R u := by
  have linT : LinearOn T := fun a ha b hb => lin a (mem_union_left _ ha) b (mem_union_left _ hb)
  constructor
  · have h := gram linT v
    have h0 : 0 ≤ ∑ x, som T v x ^ 2 := Finset.sum_nonneg (fun x _ => sq_nonneg _)
    linarith
  · intro u
    set su := ∑ b ∈ R, u b with hsu
    set sv := ∑ a ∈ T, v a with hsv
    let w : Finset V → ℚ := fun a => if a ∈ T then (-su) * v a else sv * u a
    have h := gram lin w
    have h0 : 0 ≤ ∑ x, som (T ∪ R) w x ^ 2 := Finset.sum_nonneg (fun x _ => sq_nonneg _)
    have hwT : ∀ a ∈ T, w a = (-su) * v a := fun a ha => by simp only [w, ite_eq_left ha]
    have hwR : ∀ b ∈ R, w b = sv * u b := fun b hb => by
      simp only [w, ite_eq_right (fun hT => Finset.disjoint_left.1 hTR hT hb)]
    have hsom : ∑ a ∈ T ∪ R, w a = 0 := by
      rw [Finset.sum_union hTR, Finset.sum_congr rfl hwT, Finset.sum_congr rfl hwR, ← Finset.mul_sum,
        ← Finset.mul_sum]
      ring
    have hvorm : vorm (T ∪ R) w = su ^ 2 * vorm T v + sv ^ 2 * vorm R u := by
      rw [vorm_union hTR hkruis, vorm_congr hwT, vorm_congr hwR, vorm_smul, vorm_smul]
      ring
    rw [hsom, hvorm] at h
    nlinarith

/-- **Het restblok is positief definiet**, met een expliciete grens. -/
theorem rest_positief (lin : LinearOn (T ∪ R)) (hTR : Disjoint T R)
    (hkruis : ∀ a ∈ T, ∀ b ∈ R, ¬ Disjoint a b) (v : Finset V → ℚ) (hv : vorm T v < 0)
    (u : Finset V → ℚ) :
    - vorm T v * (∑ b ∈ R, |u b|) ^ 2 ≤ (∑ a ∈ T, v a) ^ 2 * vorm R u := by
  obtain ⟨hpos, h⟩ := rest_grens lin hTR hkruis v hv
  have h1 := h (fun b => |u b|)
  have h2 := vorm_abs_le R u
  nlinarith

/-- **Onafhankelijke incidentierijen.** De rijen van `R` en van een deel `Q` van `T` waarop de vorm positief
definiet is. -/
theorem onafhankelijk (lin : LinearOn (T ∪ R)) (hTR : Disjoint T R)
    (hkruis : ∀ a ∈ T, ∀ b ∈ R, ¬ Disjoint a b) (v : Finset V → ℚ) (hv : vorm T v < 0)
    {Q : Finset (Finset V)} (hQ : Q ⊆ T) (hpos : ∀ z : Finset V → ℚ, vorm Q z ≤ 0 → ∀ a ∈ Q, z a = 0)
    (c : Finset V → ℚ) (hc : ∀ x, som (R ∪ Q) c x = 0) : ∀ a ∈ R ∪ Q, c a = 0 := by
  have hRQ : Disjoint R Q := Finset.disjoint_of_subset_right hQ hTR.symm
  have hkr : ∀ a ∈ R, ∀ b ∈ Q, ¬ Disjoint a b := fun a ha b hb h => hkruis b (hQ hb) a ha h.symm
  have linS : LinearOn (R ∪ Q) := by
    intro a ha b hb
    apply lin
    · rcases mem_union.1 ha with h | h
      · exact mem_union_right _ h
      · exact mem_union_left _ (hQ h)
    · rcases mem_union.1 hb with h | h
      · exact mem_union_right _ h
      · exact mem_union_left _ (hQ h)
  have hg := gram linS c
  have hnul : ∑ x, som (R ∪ Q) c x ^ 2 = 0 := Finset.sum_eq_zero (fun x _ => by rw [hc x]; ring)
  rw [hnul, vorm_union hRQ hkr] at hg
  obtain ⟨hsv, _⟩ := rest_grens lin hTR hkruis v hv
  have hR := rest_positief lin hTR hkruis v hv c
  have hRnn : 0 ≤ vorm R c := by
    by_contra hneg
    push Not at hneg
    have h1 : 0 ≤ - vorm T v * (∑ b ∈ R, |c b|) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    nlinarith
  have hQle : vorm Q c ≤ 0 := by nlinarith [sq_nonneg (∑ a ∈ R ∪ Q, c a)]
  have hcQ := hpos c hQle
  have hQ0 : vorm Q c = 0 := by
    rw [vorm_congr (c' := fun _ => 0) hcQ]
    unfold vorm
    simp
  have hR0 : vorm R c ≤ 0 := by nlinarith [sq_nonneg (∑ a ∈ R ∪ Q, c a)]
  have habs : (∑ b ∈ R, |c b|) ^ 2 ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have : 0 < - vorm T v * (∑ b ∈ R, |c b|) ^ 2 := mul_pos (by linarith) hgt
    nlinarith
  have hsum : ∑ b ∈ R, |c b| = 0 := by
    have := sq_nonneg (∑ b ∈ R, |c b|)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm habs this)
  intro a ha
  rcases mem_union.1 ha with h | h
  · have := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => abs_nonneg (c b))).1 hsum a h
    exact abs_eq_zero.1 this
  · exact hcQ a h

omit [Fintype V] in
/-- Op een paarsgewijs snijdende familie van lijnen met minstens twee punten is de vorm positief definiet. -/
theorem kliek_positief {Q : Finset (Finset V)} (hsn : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ¬ Disjoint a b)
    (h2 : ∀ a ∈ Q, 2 ≤ a.card) (z : Finset V → ℚ) (hz : vorm Q z ≤ 0) : ∀ a ∈ Q, z a = 0 := by
  unfold vorm at hz
  have h0 : ∑ a ∈ Q, ∑ b ∈ Q, (if a ≠ b ∧ Disjoint a b then z a * z b else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro b hb
    rw [ite_eq_right (fun h => hsn a ha b hb h.1 h.2)]
  rw [h0, sub_zero] at hz
  have hnn : ∀ a ∈ Q, 0 ≤ ((a.card : ℚ) - 1) * z a ^ 2 := by
    intro a ha
    have : (2 : ℚ) ≤ (a.card : ℚ) := by exact_mod_cast h2 a ha
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hsum : ∑ a ∈ Q, ((a.card : ℚ) - 1) * z a ^ 2 = 0 := le_antisymm hz (Finset.sum_nonneg hnn)
  intro a ha
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum a ha
  have h3 : (2 : ℚ) ≤ (a.card : ℚ) := by exact_mod_cast h2 a ha
  have h4 : z a ^ 2 = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · linarith
    · exact h
  exact pow_eq_zero_iff (two_ne_zero) |>.1 h4

end Reserve

/-- De incidentierij van een lijn. -/
def rij (a : Finset V) : V → ℚ := fun x => if x ∈ a then 1 else 0

omit [Fintype V] in
theorem som_eq (S : Finset (Finset V)) (g : S → ℚ) (x : V) :
    (∑ i : S, g i • rij i.1) x =
      som S (fun a => if h : a ∈ S then g ⟨a, h⟩ else 0) x := by
  unfold som rij
  rw [Finset.sum_apply, ← Finset.sum_coe_sort S]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul, dite_eq_left i.2, Subtype.coe_eta]
  split_ifs <;> simp

/-- Lineair onafhankelijke incidentierijen: hoogstens zoveel als er punten zijn. -/
theorem card_le_of_onafhankelijk (S : Finset (Finset V))
    (h : ∀ c : Finset V → ℚ, (∀ x, som S c x = 0) → ∀ a ∈ S, c a = 0) :
    LinearIndependent ℚ (fun i : S => rij i.1) ∧ S.card ≤ Fintype.card V := by
  have hli : LinearIndependent ℚ (fun i : S => rij i.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 := h (fun a => if h : a ∈ S then g ⟨a, h⟩ else 0) (fun x => by
      rw [← som_eq, hg]
      rfl) i.1 i.2
    simpa using h1
  refine ⟨hli, ?_⟩
  have h2 := hli.fintype_card_le_finrank
  simpa using h2

/-- **De rangreserve.** `T` en `R` disjuncte delen van een lineaire familie waarin elke lijn van `T` elke lijn
van `R` snijdt; de vorm van `T` is ergens negatief; `Q ⊆ T` paarsgewijs snijdend met lijnen van minstens twee
punten. Dan `|R| + |Q| ≤ n`. -/
theorem rangreserve {T R Q : Finset (Finset V)} (lin : LinearOn (T ∪ R)) (hTR : Disjoint T R)
    (hkruis : ∀ a ∈ T, ∀ b ∈ R, ¬ Disjoint a b) (v : Finset V → ℚ) (hv : vorm T v < 0)
    (hQ : Q ⊆ T) (hsn : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ¬ Disjoint a b) (h2 : ∀ a ∈ Q, 2 ≤ a.card) :
    R.card + Q.card ≤ Fintype.card V := by
  have hRQ : Disjoint R Q := Finset.disjoint_of_subset_right hQ hTR.symm
  rw [← Finset.card_union_of_disjoint hRQ]
  exact (card_le_of_onafhankelijk (R ∪ Q)
    (onafhankelijk lin hTR hkruis v hv hQ (kliek_positief hsn h2))).2

/-- De rijen buiten het uitzonderlijke blok zijn lineair onafhankelijk. -/
theorem rest_onafhankelijk {T R : Finset (Finset V)} (lin : LinearOn (T ∪ R)) (hTR : Disjoint T R)
    (hkruis : ∀ a ∈ T, ∀ b ∈ R, ¬ Disjoint a b) (v : Finset V → ℚ) (hv : vorm T v < 0) :
    LinearIndependent ℚ (fun i : R => rij i.1) := by
  have h := onafhankelijk lin hTR hkruis v hv (Q := ∅) (empty_subset _)
    (fun _ _ a ha => absurd ha (notMem_empty a))
  rw [Finset.union_empty] at h
  exact (card_le_of_onafhankelijk R h).1

/-- **De graadreserve.** Door een punt gaan hoogstens `n - |R|` lijnen van het uitzonderlijke blok. -/
theorem graadreserve {T R : Finset (Finset V)} (lin : LinearOn (T ∪ R)) (hTR : Disjoint T R)
    (hkruis : ∀ a ∈ T, ∀ b ∈ R, ¬ Disjoint a b) (v : Finset V → ℚ) (hv : vorm T v < 0)
    (h2 : ∀ a ∈ T, 2 ≤ a.card) (x : V) :
    R.card + (T.filter (fun a => x ∈ a)).card ≤ Fintype.card V := by
  apply rangreserve lin hTR hkruis v hv (filter_subset _ _)
  · intro a ha b hb _ hd
    exact Finset.disjoint_left.1 hd (mem_filter.1 ha).2 (mem_filter.1 hb).2
  · intro a ha
    exact h2 a (mem_filter.1 ha).1

end Rangreserve

