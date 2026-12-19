module
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Finset.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic
@[expose] public section

/-! # Twee sterren: van de capaciteitsvoorwaarde naar een deelgraaf (kantgadget plus Hall)

`adj x` is de verzameling toegestane klassen van punt `x`. Indexen: kopie `(x,i)` en kantknoop `e⁻`.
Doelen: kantknoop `e⁺ = inl e` en klassekopie `inr (c,j)`. Een gebruikte kant bezet zijn `e⁺`
via een puntkopie. Daardoor moet zijn `e⁻` een klassekopie nemen: capaciteit 2, en geen
dubbel gebruik van één klasse bij één punt. -/
namespace EFLTwoStars
open Finset

variable {X C : Type*} [Fintype X] [Fintype C] [DecidableEq X] [DecidableEq C]

/-- Aantal punten van `S` waarbij klasse `c` toegestaan is. -/
def aCount (adj : X → Finset C) (S : Finset X) (c : C) : ℕ := (S.filter (fun x => c ∈ adj x)).card

/-- De toegestane doelen in het gadget. -/
def allowed (adj : X → Finset C) : (X × Fin 2) ⊕ (X × C) → Finset ((X × C) ⊕ (C × Fin 2))
  | .inl p => (adj p.1).image (fun c => Sum.inl (p.1, c))
  | .inr e => if e.2 ∈ adj e.1 then
      insert (Sum.inl e) ((univ : Finset (Fin 2)).image (fun j => Sum.inr (e.2, j)))
    else {Sum.inl e}

omit [Fintype X] in
/-- Hall in het gadget volgt uit `2|S| ≤ Σ_c min(2, a_c(S))`. -/
theorem gadget_hall (adj : X → Finset C)
    (hall : ∀ S : Finset X, 2 * S.card ≤ ∑ c, min 2 (aCount adj S c))
    (s : Finset ((X × Fin 2) ⊕ (X × C))) : s.card ≤ (s.biUnion (allowed adj)).card := by
  classical
  obtain ⟨A, hA⟩ : ∃ A, A = s.toLeft := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = s.toRight := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = A.image Prod.fst := ⟨_, rfl⟩
  obtain ⟨EP, hEP⟩ : ∃ EP : Finset (X × C),
      EP = (P ×ˢ (univ : Finset C)).filter (fun e => e.2 ∈ adj e.1) := ⟨_, rfl⟩
  have memEP : ∀ e : X × C, e ∈ EP ↔ e.1 ∈ P ∧ e.2 ∈ adj e.1 := by
    intro e; rw [hEP]; simp [mem_filter, mem_product]
  obtain ⟨BE, hBE⟩ : ∃ BE : Finset (X × C), BE = B.filter (fun e => e ∈ EP) := ⟨_, rfl⟩
  obtain ⟨BO, hBO⟩ : ∃ BO : Finset (X × C), BO = B.filter (fun e => e ∉ EP) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Finset C, K = BE.image Prod.snd := ⟨_, rfl⟩
  -- tellingen
  have cs : s.card = A.card + B.card := by rw [hA, hB, card_toLeft_add_card_toRight]
  have cA : A.card ≤ 2 * P.card := by
    have sub : A ⊆ P ×ˢ (univ : Finset (Fin 2)) := by
      intro p hp; rw [hP]; exact mem_product.mpr ⟨mem_image_of_mem _ hp, mem_univ _⟩
    have h := card_le_card sub
    rw [card_product, card_univ, Fintype.card_fin] at h
    omega
  have cB : B.card = BE.card + BO.card := by
    rw [hBE,hBO]
    exact (card_filter_add_card_filter_not _).symm
  have cEP : EP.card = (EP.filter fun e => e.2 ∈ K).card + (EP.filter fun e => e.2 ∉ K).card :=
    (card_filter_add_card_filter_not _).symm
  have cBE : BE.card ≤ (EP.filter fun e => e.2 ∈ K).card := by
    apply card_le_card
    intro e he
    have h := he
    rw [hBE] at h
    exact mem_filter.mpr ⟨(mem_filter.mp h).2, by rw [hK]; exact mem_image_of_mem _ he⟩
  -- vezels buiten K
  have fibre (c : C) (hc : c ∉ K) :
      aCount adj P c ≤ ((EP.filter fun e => e.2 ∉ K).filter fun e => e.2 = c).card := by
    have inj : Function.Injective (fun x : X => (x, c)) := fun a b h => (Prod.mk.inj h).1
    calc aCount adj P c = ((P.filter fun x => c ∈ adj x).image (fun x => (x, c))).card :=
          (card_image_of_injective _ inj).symm
      _ ≤ _ := by
          apply card_le_card
          intro e he
          obtain ⟨x, hx, rfl⟩ := mem_image.mp he
          obtain ⟨hxP, hxc⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨(memEP (x, c)).mpr ⟨hxP, hxc⟩, hc⟩, rfl⟩
  have cNotK : (∑ c, if c ∈ K then 0 else aCount adj P c) ≤ (EP.filter fun e => e.2 ∉ K).card := by
    rw [card_eq_sum_card_fiberwise (s := EP.filter fun e => e.2 ∉ K) (f := Prod.snd)
      (t := univ) (fun _ _ => mem_univ _)]
    apply sum_le_sum
    intro c _
    by_cases hc : c ∈ K
    · simp only [hc, ↓reduceIte]; exact Nat.zero_le _
    · simp only [hc, ↓reduceIte]; exact fibre c hc
  -- de Hall-ongelijkheid op P, gesplitst langs K
  have hallP := hall P
  have split : ∑ c, min 2 (aCount adj P c) ≤
      2 * K.card + ∑ c, (if c ∈ K then 0 else aCount adj P c) := by
    have h1 : ∑ c, min 2 (aCount adj P c) ≤
        ∑ c, ((if c ∈ K then 2 else 0) + (if c ∈ K then 0 else aCount adj P c)) := by
      apply sum_le_sum
      intro c _
      by_cases hc : c ∈ K
      · simp only [hc, ↓reduceIte, Nat.add_zero]; exact min_le_left _ _
      · simp only [hc, ↓reduceIte, Nat.zero_add]; exact min_le_right _ _
    have h2 : ∑ c, (if c ∈ K then (2:ℕ) else 0) = 2 * K.card := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul, mul_comm]
    rw [sum_add_distrib, h2] at h1
    exact h1
  -- ondergrens voor de buren
  have W : (EP ∪ BO).disjSum (K ×ˢ (univ : Finset (Fin 2))) ⊆ s.biUnion (allowed adj) := by
    intro z hz
    rcases z with e | ⟨c, j⟩
    · rw [inl_mem_disjSum] at hz
      rcases mem_union.mp hz with he | he
      · obtain ⟨hp, ha⟩ := (memEP e).mp he
        rw [hP] at hp
        obtain ⟨p, hpA, hpe⟩ := mem_image.mp hp
        refine mem_biUnion.mpr ⟨Sum.inl p, ?_, ?_⟩
        · rw [hA] at hpA; exact mem_toLeft.mp hpA
        · simp only [allowed, mem_image]
          exact ⟨e.2, by rw [hpe]; exact ha, by rw [hpe]⟩
      · have h := he
        rw [hBO] at h
        have heB : e ∈ B := (mem_filter.mp h).1
        refine mem_biUnion.mpr ⟨Sum.inr e, ?_, ?_⟩
        · rw [hB] at heB; exact mem_toRight.mp heB
        · simp only [allowed]
          split <;> simp
    · rw [inr_mem_disjSum, mem_product] at hz
      obtain ⟨hc, -⟩ := hz
      rw [hK] at hc
      obtain ⟨e, heBE, rfl⟩ := mem_image.mp hc
      have h := heBE
      rw [hBE] at h
      obtain ⟨heB, heEP⟩ := mem_filter.mp h
      have ha := ((memEP e).mp heEP).2
      refine mem_biUnion.mpr ⟨Sum.inr e, ?_, ?_⟩
      · rw [hB] at heB; exact mem_toRight.mp heB
      · simp [allowed, ha]
  have cW : ((EP ∪ BO).disjSum (K ×ˢ (univ : Finset (Fin 2)))).card =
      EP.card + BO.card + 2 * K.card := by
    rw [card_disjSum, card_union_of_disjoint, card_product, card_univ, Fintype.card_fin]
    · ring
    · exact disjoint_left.mpr fun e h1 h2 => by
        have h := h2
        rw [hBO] at h
        exact (mem_filter.mp h).2 h1
  have cU := card_le_card W
  rw [cW] at cU
  omega

private theorem fin2 (i i' : Fin 2) (h : i ≠ i') : (i = 0 ∧ i' = 1) ∨ (i = 1 ∧ i' = 0) := by
  fin_cases i <;> fin_cases i' <;> simp_all

/-- **Hoofdrichting.** Uit de capaciteitsvoorwaarde volgt een keuze van twee verschillende
toegestane klassen per punt, waarbij elke klasse hoogstens twee keer gekozen wordt. -/
theorem two_factor (adj : X → Finset C)
    (hall : ∀ S : Finset X, 2 * S.card ≤ ∑ c, min 2 (aCount adj S c)) :
    ∃ g : X → Fin 2 → C, (∀ x i, g x i ∈ adj x) ∧ (∀ x, g x 0 ≠ g x 1) ∧
      ∀ c, (univ.filter (fun p : X × Fin 2 => g p.1 p.2 = c)).card ≤ 2 := by
  classical
  obtain ⟨f, inj, mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' (allowed adj)).mp
    (gadget_hall adj hall)
  have pick (x : X) (i : Fin 2) : ∃ c, c ∈ adj x ∧ f (Sum.inl (x, i)) = Sum.inl (x, c) := by
    have h := mem (Sum.inl (x, i))
    simp only [allowed, mem_image] at h
    obtain ⟨c, hc, e⟩ := h
    exact ⟨c, hc, e.symm⟩
  choose g gadj gspec using pick
  have distinct (x : X) : g x 0 ≠ g x 1 := by
    intro h
    have e := inj ((gspec x 0).trans
      ((congrArg (fun c => (Sum.inl (x, c) : (X × C) ⊕ (C × Fin 2))) h).trans (gspec x 1).symm))
    simp at e
  refine ⟨g, gadj, distinct, ?_⟩
  intro c
  have slot (x : X) (i : Fin 2) (hg : g x i = c) : ∃ j, f (Sum.inr (x, c)) = Sum.inr (c, j) := by
    have hc : c ∈ adj x := by rw [← hg]; exact gadj x i
    have gi : f (Sum.inl (x, i)) = Sum.inl (x, c) := by rw [gspec x i, hg]
    have h := mem (Sum.inr (x, c))
    simp only [allowed, hc, ↓reduceIte, mem_insert, mem_image, mem_univ, true_and] at h
    rcases h with h | ⟨j, hj⟩
    · exfalso
      have e := inj (h.trans gi.symm)
      simp at e
    · exact ⟨j, hj.symm⟩
  by_contra! big
  let φ : X × Fin 2 → Fin 2 := fun p => Sum.elim (fun _ => 0) Prod.snd (f (Sum.inr (p.1, c)))
  have card2 : (univ : Finset (Fin 2)).card <
      (univ.filter (fun p : X × Fin 2 => g p.1 p.2 = c)).card := by simpa using big
  obtain ⟨p, hp, q, hq, ne, same⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to card2 (f := φ) (fun _ _ => mem_univ _)
  have hp' := (mem_filter.mp hp).2
  have hq' := (mem_filter.mp hq).2
  obtain ⟨j, hj⟩ := slot p.1 p.2 hp'
  obtain ⟨k, hk⟩ := slot q.1 q.2 hq'
  have jk : j = k := by
    have a : φ p = j := by simp only [φ, hj, Sum.elim_inr]
    have b : φ q = k := by simp only [φ, hk, Sum.elim_inr]
    rw [← a, ← b]
    exact same
  have first : p.1 = q.1 := by
    have e := inj (hj.trans ((by rw [jk] :
      (Sum.inr (c, j) : (X × C) ⊕ (C × Fin 2)) = Sum.inr (c, k)).trans hk.symm))
    simpa using e
  have second : p.2 ≠ q.2 := fun h => ne (Prod.ext first h)
  have hq'' : g p.1 q.2 = c := by rw [first]; exact hq'
  apply distinct p.1
  rcases fin2 p.2 q.2 second with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0] at hp'; rw [h1] at hq''; exact hp'.trans hq''.symm
  · rw [h0] at hp'; rw [h1] at hq''; exact hq''.trans hp'.symm

omit [Fintype X] in
/-- Brug naar `hall_phi`: met `adj x` = de klassen die `x` missen is `aCount = |N c ∩ S|`. -/
theorem aCount_eq (N : C → Finset X) (S : Finset X) (c : C) :
    aCount (fun x => univ.filter fun c => x ∈ N c) S c = (N c ∩ S).card := by
  unfold aCount
  congr 1
  ext x
  simp [and_comm]

end EFLTwoStars
