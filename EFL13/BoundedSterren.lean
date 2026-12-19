module
public import EFL13.BoundedVers
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
@[expose] public section

/-!
# De sterinductie, los van de meetkunde

Stralen `R` zijn verdeeld over sterren (`ster : ρ → ι`, met waarden in `S`) en hebben een symmetrische relatie
`raakt`. Elke straal raakt hoogstens `u` stralen van een andere ster, elke ster heeft hoogstens `K` stralen, er zijn
hoogstens `2K + 1` stralen en `|S|·u ≤ K`. Dan bestaat een kleuring van de stralen met `K` kleuren waarin rakende
stralen verschillen (`sterinductie`).

Het bewijs kleurt de sterren in oplopende grootte. De invariant na elke ster: elke kleur is hoogstens één keer
gebruikt, of elke kleur is minstens één keer gebruikt. Eén stap is `sterstap`; die gebruikt `fresh_hall` van Codex
(`FreshHall.lean`, onveranderde kopie) en `exists_vers`.
-/

namespace UniverseelLean

open Finset

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

/-- Het aantal stralen in de sterren van `s` dat kleur `c` heeft. -/
def gebruikt (R : Finset ρ) (ster : ρ → ι) (s : Finset ι) (g : ρ → ℕ) (c : ℕ) : ℕ :=
  (R.filter fun x => ster x ∈ s ∧ g x = c).card

/-- De kleuren die straal `x` nog mag krijgen: geen kleur van een straal uit de sterren van `s` die `x` raakt. -/
def toegestaan (R : Finset ρ) (ster : ρ → ι) (raakt : ρ → ρ → Prop) [DecidableRel raakt]
    (s : Finset ι) (g : ρ → ℕ) (K : ℕ) (x : ρ) : Finset (Fin K) :=
  univ.filter fun c => ∀ y ∈ R, ster y ∈ s → raakt y x → g y ≠ c.1

omit [DecidableEq ρ] in
theorem mem_toegestaan {R : Finset ρ} {ster : ρ → ι} {raakt : ρ → ρ → Prop} [DecidableRel raakt]
    {s : Finset ι} {g : ρ → ℕ} {K : ℕ} {x : ρ} {c : Fin K} :
    c ∈ toegestaan R ster raakt s g K x ↔ ∀ y ∈ R, ster y ∈ s → raakt y x → g y ≠ c.1 := by
  simp [toegestaan]

/-- **Eén stap.** Zijn de sterren van `s` gekleurd met de invariant, en is `a` een nieuwe ster die minstens zo
groot is als elke ster van `s`, dan kan ook `a` gekleurd worden met behoud van de invariant. -/
theorem sterstap (S : Finset ι) (R : Finset ρ) (ster : ρ → ι) (raakt : ρ → ρ → Prop)
    [DecidableRel raakt] (K u : ℕ)
    (symm : ∀ x y, raakt x y → raakt y x)
    (G : ∀ y ∈ R, ∀ p ∈ S, p ≠ ster y → ∀ T ⊆ R, (∀ x ∈ T, ster x = p ∧ raakt y x) → T.card ≤ u)
    (H1 : ∀ p ∈ S, ∀ T ⊆ R, (∀ x ∈ T, ster x = p) → T.card ≤ K)
    (H4 : R.card ≤ 2 * K + 1) (H5 : S.card * u ≤ K)
    (s : Finset ι) (a : ι) (has : a ∉ s) (hsub : insert a s ⊆ S)
    (hmax : ∀ q ∈ s, (R.filter fun x => ster x = q).card ≤ (R.filter fun x => ster x = a).card)
    (g : ρ → ℕ) (hgK : ∀ x ∈ R, ster x ∈ s → g x < K)
    (hgp : ∀ x ∈ R, ∀ y ∈ R, ster x ∈ s → ster y ∈ s → x ≠ y → raakt x y → g x ≠ g y)
    (hginv : (∀ c : Fin K, gebruikt R ster s g c ≤ 1) ∨ ∀ c : Fin K, 1 ≤ gebruikt R ster s g c) :
    ∃ g' : ρ → ℕ, (∀ x ∈ R, ster x ∈ insert a s → g' x < K) ∧
      (∀ x ∈ R, ∀ y ∈ R, ster x ∈ insert a s → ster y ∈ insert a s → x ≠ y → raakt x y →
        g' x ≠ g' y) ∧
      ((∀ c : Fin K, gebruikt R ster (insert a s) g' c ≤ 1) ∨
        ∀ c : Fin K, 1 ≤ gebruikt R ster (insert a s) g' c) := by
  have haS : a ∈ S := hsub (mem_insert_self a s)
  have hsS : s ⊆ S := (subset_insert a s).trans hsub
  have hcardS : s.card + 1 ≤ S.card := by
    rw [← card_insert_of_notMem has]
    exact card_le_card hsub
  have hsu : s.card * u + u ≤ K := by
    have h := Nat.mul_le_mul_right u hcardS
    rw [Nat.add_mul, Nat.one_mul] at h
    omega
  have hA : ∀ i : ↥(R.filter fun x => ster x = a), i.1 ∈ R ∧ ster i.1 = a :=
    fun i => mem_filter.1 i.2
  have hAcard : (R.filter fun x => ster x = a).card ≤ K :=
    H1 a haS _ (filter_subset _ _) (fun x hx => (mem_filter.1 hx).2)
  have hnot : ∀ y, ster y ∈ s → a ≠ ster y := fun y hys e => has (e ▸ hys)
  have hproc : (R.filter fun x => ster x ∈ s).card + (R.filter fun x => ster x = a).card
      ≤ R.card := by
    have h1 := card_filter_add_card_filter_not (s := R) (fun x => ster x ∈ s)
    have h2 : (R.filter fun x => ster x = a) ⊆ R.filter fun x => ¬ ster x ∈ s := by
      intro x hx
      obtain ⟨hxR, hxa⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨hxR, fun h => has (hxa ▸ h)⟩
    have h3 := card_le_card h2
    omega
  have hsum : ∑ c : Fin K, gebruikt R ster s g c = (R.filter fun x => ster x ∈ s).card := by
    have h1 : (R.filter fun x => ster x ∈ s).card
        = ∑ n ∈ range K, ((R.filter fun x => ster x ∈ s).filter fun x => g x = n).card :=
      card_eq_sum_card_fiberwise (fun x hx => mem_coe.2 (mem_range.2
        (hgK x (mem_filter.1 (mem_coe.1 hx)).1 (mem_filter.1 (mem_coe.1 hx)).2)))
    rw [h1, ← Fin.sum_univ_eq_sum_range
      (fun n => ((R.filter fun x => ster x ∈ s).filter fun x => g x = n).card) K]
    refine sum_congr rfl (fun c _ => ?_)
    unfold gebruikt
    rw [filter_filter]
  have hproc_le : (R.filter fun x => ster x ∈ s).card
      ≤ s.card * (R.filter fun x => ster x = a).card := by
    have hsubB : (R.filter fun x => ster x ∈ s) ⊆ s.biUnion fun q => R.filter fun x => ster x = q := by
      intro x hx
      obtain ⟨hxR, hxs⟩ := mem_filter.1 hx
      exact mem_biUnion.2 ⟨ster x, hxs, mem_filter.2 ⟨hxR, rfl⟩⟩
    exact (card_le_card hsubB).trans (card_biUnion_le_card_mul _ _ _ hmax)
  -- de voorwaarden van `fresh_hall`
  have room : Fintype.card ↥(R.filter fun x => ster x = a) ≤ Fintype.card (Fin K) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact hAcard
  have small : ∀ i : ↥(R.filter fun x => ster x = a),
      u ≤ (toegestaan R ster raakt s g K i.1).card := by
    intro i
    obtain ⟨hiR, hia⟩ := hA i
    have hN : (R.filter fun y => ster y ∈ s ∧ raakt y i.1).card ≤ s.card * u := by
      have hsubN : (R.filter fun y => ster y ∈ s ∧ raakt y i.1) ⊆
          s.biUnion fun q => R.filter fun y => ster y = q ∧ raakt i.1 y := by
        intro y hy
        obtain ⟨hyR, hys, hyr⟩ := mem_filter.1 hy
        exact mem_biUnion.2 ⟨ster y, hys, mem_filter.2 ⟨hyR, rfl, symm _ _ hyr⟩⟩
      refine (card_le_card hsubN).trans (card_biUnion_le_card_mul _ _ _ ?_)
      intro q hq
      exact G i.1 hiR q (hsS hq) (fun e => has ((e.trans hia) ▸ hq)) _ (filter_subset _ _)
        (fun x hx => (mem_filter.1 hx).2)
    have hw : ∀ c ∈ (univ.filter fun c : Fin K =>
        ¬ ∀ y ∈ R, ster y ∈ s → raakt y i.1 → g y ≠ c.1),
        ∃ y ∈ R.filter (fun y => ster y ∈ s ∧ raakt y i.1), g y = c.1 := by
      intro c hc
      by_contra hno
      apply (mem_filter.1 hc).2
      intro y hyR hys hyr hgy
      exact hno ⟨y, mem_filter.2 ⟨hyR, hys, hyr⟩, hgy⟩
    have hbl : (univ.filter fun c : Fin K =>
        ¬ ∀ y ∈ R, ster y ∈ s → raakt y i.1 → g y ≠ c.1).card
        ≤ (R.filter fun y => ster y ∈ s ∧ raakt y i.1).card := by
      apply card_le_card_of_injOn (fun c : Fin K =>
        if h : ∃ y ∈ R.filter (fun y => ster y ∈ s ∧ raakt y i.1), g y = c.1 then h.choose
        else i.1)
      · intro c hc
        have h := hw c hc
        simp only [dite_eq_left h]
        exact h.choose_spec.1
      · intro c hc c' hc' e
        have h := hw c hc
        have h' := hw c' hc'
        simp only [dite_eq_left h, dite_eq_left h'] at e
        exact Fin.ext (h.choose_spec.2.symm.trans ((congrArg g e).trans h'.choose_spec.2))
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin K)))
      (fun c : Fin K => ∀ y ∈ R, ster y ∈ s → raakt y i.1 → g y ≠ c.1)
    rw [card_univ, Fintype.card_fin] at hsplit
    unfold toegestaan
    omega
  have miss : ∀ c : Fin K, (univ.filter fun i : ↥(R.filter fun x => ster x = a) =>
      c ∉ toegestaan R ster raakt s g K i.1).card ≤ u * gebruikt R ster s g c := by
    intro c
    have hsubM : ((univ.filter fun i : ↥(R.filter fun x => ster x = a) =>
        c ∉ toegestaan R ster raakt s g K i.1).image Subtype.val) ⊆
        (R.filter fun y => ster y ∈ s ∧ g y = c.1).biUnion
          fun y => R.filter fun x => ster x = a ∧ raakt y x := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      have hc : c ∉ toegestaan R ster raakt s g K i.1 := (mem_filter.1 hi).2
      by_contra hno
      apply hc
      rw [mem_toegestaan]
      intro y hyR hys hyr hgy
      exact hno (mem_biUnion.2 ⟨y, mem_filter.2 ⟨hyR, hys, hgy⟩,
        mem_filter.2 ⟨(hA i).1, (hA i).2, hyr⟩⟩)
    have hcard := card_le_card hsubM
    rw [card_image_of_injective _ Subtype.val_injective] at hcard
    have hG : ∀ y ∈ R.filter (fun y => ster y ∈ s ∧ g y = c.1),
        (R.filter fun x => ster x = a ∧ raakt y x).card ≤ u := by
      intro y hy
      obtain ⟨hyR, hys, -⟩ := mem_filter.1 hy
      exact G y hyR a haS (hnot y hys) _ (filter_subset _ _) (fun x hx => (mem_filter.1 hx).2)
    have hb := card_biUnion_le_card_mul (R.filter fun y => ster y ∈ s ∧ g y = c.1)
      (fun y => R.filter fun x => ster x = a ∧ raakt y x) u hG
    unfold gebruikt
    rw [mul_comm]
    exact hcard.trans hb
  have budget : (∑ c : Fin K, gebruikt R ster s g c)
      + Fintype.card ↥(R.filter fun x => ster x = a) ≤ 2 * Fintype.card (Fin K) + 1 := by
    rw [hsum, Fintype.card_coe, Fintype.card_fin]
    omega
  have last : (∑ c : Fin K, gebruikt R ster s g c)
      + Fintype.card ↥(R.filter fun x => ster x = a) = 2 * Fintype.card (Fin K) + 1 →
      2 * u < Fintype.card ↥(R.filter fun x => ster x = a) := by
    rw [hsum, Fintype.card_coe, Fintype.card_fin]
    intro heq
    have h2 := Nat.mul_le_mul_right (R.filter fun x => ster x = a).card hcardS
    rw [Nat.add_mul, Nat.one_mul] at h2
    have h3 : S.card * (2 * u) < S.card * (R.filter fun x => ster x = a).card := by
      have e : S.card * (2 * u) = 2 * (S.card * u) := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left h3
  obtain ⟨f0, hf0⟩ := EFLPacking.fresh_hall
    (fun i : ↥(R.filter fun x => ster x = a) => toegestaan R ster raakt s g K i.1)
    (fun c : Fin K => gebruikt R ster s g c) u room small miss hginv budget last
  have vrij : ∀ (i : ↥(R.filter fun x => ster x = a)) (c : Fin K),
      gebruikt R ster s g c = 0 → c ∈ toegestaan R ster raakt s g K i.1 := by
    intro i c h0
    rw [mem_toegestaan]
    intro y hyR hys _ hgy
    have hmem : y ∈ R.filter fun x => ster x ∈ s ∧ g x = c.1 := mem_filter.2 ⟨hyR, hys, hgy⟩
    unfold gebruikt at h0
    rw [card_eq_zero] at h0
    rw [h0] at hmem
    exact notMem_empty _ hmem
  obtain ⟨fv, hinj, hallow, hvers⟩ := exists_vers
    (fun i : ↥(R.filter fun x => ster x = a) => toegestaan R ster raakt s g K i.1)
    (fun c : Fin K => gebruikt R ster s g c) vrij ⟨f0, hf0⟩
  have hvers' : (∀ i, gebruikt R ster s g (fv i) = 0) ∨
      ∀ c : Fin K, gebruikt R ster s g c = 0 → ∃ i, fv i = c := hvers
  -- de nieuwe kleuring
  obtain ⟨g', hg'A, hg'n⟩ : ∃ g' : ρ → ℕ,
      (∀ i : ↥(R.filter fun x => ster x = a), g' i.1 = fv i) ∧
      (∀ x, x ∉ R.filter (fun x => ster x = a) → g' x = g x) :=
    ⟨fun x => if h : x ∈ R.filter (fun x => ster x = a) then (fv ⟨x, h⟩ : ℕ) else g x,
      fun i => by simp only [dite_eq_left i.2, Subtype.coe_eta],
      fun x hx => by simp only [dite_eq_right hx]⟩
  have hcase : ∀ x ∈ R, ster x ∈ insert a s →
      (x ∈ R.filter (fun x => ster x = a)) ∨
        (x ∉ R.filter (fun x => ster x = a) ∧ ster x ∈ s) := by
    intro x hxR hxs
    by_cases hxa : ster x = a
    · exact Or.inl (mem_filter.2 ⟨hxR, hxa⟩)
    · exact Or.inr ⟨fun h => hxa (mem_filter.1 h).2, (mem_insert.1 hxs).resolve_left hxa⟩
  have hnA : ∀ x, ster x ∈ s → x ∉ R.filter (fun x => ster x = a) :=
    fun x hxs h => has ((mem_filter.1 h).2 ▸ hxs)
  refine ⟨g', ?_, ?_, ?_⟩
  · intro x hxR hxs
    rcases hcase x hxR hxs with hx | ⟨hx, hxs'⟩
    · have ex : g' x = fv ⟨x, hx⟩ := hg'A ⟨x, hx⟩
      rw [ex]
      exact (fv ⟨x, hx⟩).2
    · rw [hg'n x hx]
      exact hgK x hxR hxs'
  · intro x hxR y hyR hxs hys hne hr
    rcases hcase x hxR hxs with hx | ⟨hx, hxs'⟩ <;> rcases hcase y hyR hys with hy | ⟨hy, hys'⟩
    · have ex : g' x = fv ⟨x, hx⟩ := hg'A ⟨x, hx⟩
      have ey : g' y = fv ⟨y, hy⟩ := hg'A ⟨y, hy⟩
      rw [ex, ey]
      intro e
      exact hne (congrArg Subtype.val (hinj (Fin.ext e)))
    · have ex : g' x = fv ⟨x, hx⟩ := hg'A ⟨x, hx⟩
      rw [ex, hg'n y hy]
      exact ((mem_toegestaan.1 (hallow ⟨x, hx⟩)) y hyR hys' (symm _ _ hr)).symm
    · have ey : g' y = fv ⟨y, hy⟩ := hg'A ⟨y, hy⟩
      rw [hg'n x hx, ey]
      exact (mem_toegestaan.1 (hallow ⟨y, hy⟩)) x hxR hxs' hr
    · rw [hg'n x hx, hg'n y hy]
      exact hgp x hxR y hyR hxs' hys' hne hr
  · have ha : ∀ c : Fin K, gebruikt R ster s g c ≤ gebruikt R ster (insert a s) g' c := by
      intro c
      unfold gebruikt
      apply card_le_card
      intro x hx
      obtain ⟨hxR, hxs, hgx⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨hxR, mem_insert_of_mem hxs, by rw [hg'n x (hnA x hxs)]; exact hgx⟩
    have hb : ∀ i, 1 ≤ gebruikt R ster (insert a s) g' (fv i) := by
      intro i
      unfold gebruikt
      exact card_pos.2 ⟨i.1, mem_filter.2 ⟨(hA i).1, by rw [(hA i).2]; exact mem_insert_self a s,
        hg'A i⟩⟩
    have hc : ∀ c : Fin K, (∀ i, fv i ≠ c) →
        gebruikt R ster (insert a s) g' c ≤ gebruikt R ster s g c := by
      intro c hno
      unfold gebruikt
      apply card_le_card
      intro x hx
      obtain ⟨hxR, hxs, hgx⟩ := mem_filter.1 hx
      rcases hcase x hxR hxs with hxA | ⟨hxA, hxs'⟩
      · exfalso
        have ex : g' x = fv ⟨x, hxA⟩ := hg'A ⟨x, hxA⟩
        exact hno ⟨x, hxA⟩ (Fin.ext (ex.symm.trans hgx))
      · exact mem_filter.2 ⟨hxR, hxs', by rw [← hg'n x hxA]; exact hgx⟩
    have hd : ∀ i, gebruikt R ster (insert a s) g' (fv i) ≤ gebruikt R ster s g (fv i) + 1 := by
      intro i
      unfold gebruikt
      refine (card_le_card
        (t := insert i.1 (R.filter fun x => ster x ∈ s ∧ g x = (fv i : ℕ))) ?_).trans
        (card_insert_le _ _)
      intro x hx
      obtain ⟨hxR, hxs, hgx⟩ := mem_filter.1 hx
      rcases hcase x hxR hxs with hxA | ⟨hxA, hxs'⟩
      · have ex : g' x = fv ⟨x, hxA⟩ := hg'A ⟨x, hxA⟩
        have hi : (⟨x, hxA⟩ : ↥(R.filter fun x => ster x = a)) = i :=
          hinj (Fin.ext (ex.symm.trans hgx))
        exact mem_insert.2 (Or.inl (congrArg Subtype.val hi))
      · exact mem_insert.2 (Or.inr (mem_filter.2 ⟨hxR, hxs', by rw [← hg'n x hxA]; exact hgx⟩))
    rcases hginv with h1 | h1
    · rcases hvers' with hv | hv
      · left
        intro c
        by_cases hcr : ∃ i, fv i = c
        · obtain ⟨i, rfl⟩ := hcr
          have h2 := hd i
          have h3 := hv i
          omega
        · have h2 := hc c (fun i e => hcr ⟨i, e⟩)
          have h3 := h1 c
          omega
      · right
        intro c
        by_cases h0 : gebruikt R ster s g c = 0
        · obtain ⟨i, rfl⟩ := hv c h0
          exact hb i
        · have h2 := ha c
          omega
    · right
      intro c
      have h2 := ha c
      have h3 := h1 c
      omega

/-- **Sterinductie.** Onder de vier tellingen bestaat een kleuring van de stralen met `K` kleuren waarin rakende
stralen verschillende kleuren krijgen. -/
theorem sterinductie (S : Finset ι) (R : Finset ρ) (ster : ρ → ι) (raakt : ρ → ρ → Prop)
    [DecidableRel raakt] (K u : ℕ)
    (hster : ∀ x ∈ R, ster x ∈ S)
    (symm : ∀ x y, raakt x y → raakt y x)
    (G : ∀ y ∈ R, ∀ p ∈ S, p ≠ ster y → ∀ T ⊆ R, (∀ x ∈ T, ster x = p ∧ raakt y x) → T.card ≤ u)
    (H1 : ∀ p ∈ S, ∀ T ⊆ R, (∀ x ∈ T, ster x = p) → T.card ≤ K)
    (H4 : R.card ≤ 2 * K + 1) (H5 : S.card * u ≤ K) :
    ∃ g : ρ → ℕ, (∀ x ∈ R, g x < K) ∧ ∀ x ∈ R, ∀ y ∈ R, x ≠ y → raakt x y → g x ≠ g y := by
  have key : ∀ s : Finset ι, s ⊆ S → ∃ g : ρ → ℕ, (∀ x ∈ R, ster x ∈ s → g x < K) ∧
      (∀ x ∈ R, ∀ y ∈ R, ster x ∈ s → ster y ∈ s → x ≠ y → raakt x y → g x ≠ g y) ∧
      ((∀ c : Fin K, gebruikt R ster s g c ≤ 1) ∨ ∀ c : Fin K, 1 ≤ gebruikt R ster s g c) := by
    intro s
    refine induction_on_max_value (fun p => (R.filter fun x => ster x = p).card) s ?_ ?_
    · intro _
      refine ⟨fun _ => 0, ?_, ?_, Or.inl ?_⟩
      · intro x _ hx
        exact absurd hx (notMem_empty _)
      · intro x _ y _ hx
        exact absurd hx (notMem_empty _)
      · intro c
        simp [gebruikt]
    · intro a s has hmax ih hsub
      obtain ⟨g, hgK, hgp, hginv⟩ := ih ((subset_insert a s).trans hsub)
      exact sterstap S R ster raakt K u symm G H1 H4 H5 s a has hsub hmax g hgK hgp hginv
  obtain ⟨g, hgK, hgp, -⟩ := key S (Subset.refl S)
  exact ⟨g, fun x hx => hgK x hx (hster x hx),
    fun x hx y hy hne hr => hgp x hx y hy (hster x hx) (hster y hy) hne hr⟩

end UniverseelLean

