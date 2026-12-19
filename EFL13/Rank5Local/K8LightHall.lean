module
public import EFL13.Rank5Local.K8FinishStars
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Tactic
@[expose] public section

/-! # Twee ongebruikte ankers, één licht gebruikt anker: profielen (1,3,4) en (1,4,4)

Het lichte anker krijgt een systeem van verschillende representanten via Hall (lijsten ≥ 5, klasselast ≤ 4).
Een zwaar anker krijgt een kleine SDR (lijsten ≥ 2, hoogstens 2 kruisparen). Twee zware
ankers met kruisparen zijn uitgesloten door Σp ≥ 8. De sterren komen uit `finish_stars`. -/
namespace EFLK8CrossColours
open Finset
variable {C : Type*} [Fintype C] [DecidableEq C]

omit [Fintype C] in
/-- Hall met een kleine indexverzameling. -/
theorem small_hall {ι : Type*} [Fintype ι] (lst : ι → Finset C)
    (big : ∀ i, Fintype.card ι ≤ (lst i).card) :
    ∃ f : ι → C, Function.Injective f ∧ ∀ i, f i ∈ lst i := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' lst).mp
  intro s
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  · exact (card_le_univ s).trans ((big i).trans (card_le_card (subset_biUnion_of_mem lst hi)))

/-- Het lichte anker: lijsten ≥ 5 en elke klasse in ≤ 4 lijsten, dus 4|⋃| ≥ 5|S|. -/
theorem light_hall (pts : C → Finset (Fin 8)) (U : Finset (Fin 8)) (t : Finset C)
    (miss6 : ∀ x, (univ.filter (fun c => x ∉ pts c)).card = 6)
    (four : ∀ c, (univ.filter (fun x => x ∉ pts c)).card ≤ 4) (t1 : t.card ≤ 1) :
    ∃ f : U → C, Function.Injective f ∧ ∀ x : U, (x : Fin 8) ∉ pts (f x) ∧ f x ∉ t := by
  classical
  let lst : U → Finset C := fun x => (univ.filter (fun c => (x : Fin 8) ∉ pts c)) \ t
  have five (x : U) : 5 ≤ (lst x).card := by
    have m := miss6 x
    have h : (univ.filter (fun c => (x : Fin 8) ∉ pts c)).card ≤ (lst x).card + t.card := by
      refine (card_le_card ?_).trans (card_union_le _ _)
      intro c hc
      by_cases ht : c ∈ t
      · exact mem_union_right _ ht
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hc, ht⟩)
    omega
  obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' lst).mp (by
    intro s
    have lower : 5 * s.card ≤ ∑ x ∈ s, (lst x).card := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun x _ => five x
    have dc : ∑ x ∈ s, (lst x).card = ∑ c, (s.filter (fun x => c ∈ lst x)).card := by
      calc ∑ x ∈ s, (lst x).card = ∑ x ∈ s, ∑ c, if c ∈ lst x then 1 else 0 := by
            apply sum_congr rfl
            intro x _
            rw [← card_filter, filter_mem_eq_inter, univ_inter]
        _ = ∑ c, ∑ x ∈ s, if c ∈ lst x then 1 else 0 := sum_comm
        _ = ∑ c, (s.filter (fun x => c ∈ lst x)).card := by
            apply sum_congr rfl
            intro c _
            rw [card_filter]
    have up : ∑ c, (s.filter (fun x => c ∈ lst x)).card ≤
        ∑ c, (if c ∈ s.biUnion lst then (4 : ℕ) else 0) := by
      apply sum_le_sum
      intro c _
      by_cases hc : c ∈ s.biUnion lst
      · simp only [hc, ↓reduceIte]
        calc (s.filter (fun x => c ∈ lst x)).card
            = ((s.filter (fun x => c ∈ lst x)).map (Function.Embedding.subtype _)).card :=
              (card_map _).symm
          _ ≤ (univ.filter (fun y => y ∉ pts c)).card := by
              apply card_le_card
              intro y hy
              obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
              have hcx := (mem_filter.mp hx).2
              exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_sdiff.mp hcx).1).2⟩
          _ ≤ 4 := four c
      · simp only [hc, ↓reduceIte]
        apply Nat.le_zero.mpr
        apply card_eq_zero.mpr
        apply filter_eq_empty_iff.mpr
        intro x hx hcx
        exact hc (mem_biUnion.mpr ⟨x, hx, hcx⟩)
    have up2 : ∑ c, (if c ∈ s.biUnion lst then (4 : ℕ) else 0) = 4 * (s.biUnion lst).card := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul, mul_comm]
    omega)
  refine ⟨f, inj, fun x => ?_⟩
  have m := hf x
  exact ⟨(mem_filter.mp (mem_sdiff.mp m).1).2, (mem_sdiff.mp m).2⟩

/-- **Eindtheorema.** Twee ongebruikte ankers. Eén gebruikt anker `ℓ` met één paar, de andere met
≥ 3 paren, en samen ≥ 8. Dan bestaan kruiskleuren met alle eigenschappen van `cross_colours`. -/
theorem cross_colours_light (pts : C → Finset (Fin 8)) (tri : Fin 3 → Finset C)
    (cov : Fin 3 → Finset (Fin 8)) (ℓ : Fin 3)
    (miss6 : ∀ x, (univ.filter (fun c => x ∉ pts c)).card = 6)
    (four : ∀ c, (univ.filter (fun x => x ∉ pts c)).card ≤ 4)
    (size : ∀ j, (cov j).card = 2 * (tri j).card)
    (light : (tri ℓ).card = 1)
    (heavy : ∀ j, j ≠ ℓ → 3 ≤ (tri j).card)
    (total : 8 ≤ ∑ j, (tri j).card) :
    ∃ (col : Fin 3 × Fin 8 → C) (σ τ : Fin 8 → C),
      (∀ j x, x ∉ cov j → x ∉ pts (col (j, x)) ∧ col (j, x) ∉ tri j) ∧
      (∀ j x y, x ∉ cov j → y ∉ cov j → x ≠ y → col (j, x) ≠ col (j, y)) ∧
      (∀ j j' x, x ∉ cov j → x ∉ cov j' → j ≠ j' → col (j, x) ≠ col (j', x)) ∧
      Function.Injective σ ∧ Function.Injective τ ∧
      (∀ x, x ∉ pts (σ x) ∧ x ∉ pts (τ x) ∧ σ x ≠ τ x) ∧
      (∀ x j, x ∉ cov j → σ x ≠ col (j, x) ∧ τ x ≠ col (j, x)) := by
  classical
  have : Nonempty C := by
    obtain ⟨c, -⟩ := card_pos.mp (by rw [miss6 0]; norm_num :
      0 < (univ.filter (fun c => (0 : Fin 8) ∉ pts c)).card)
    exact ⟨c⟩
  have le7 (j : Fin 3) (x : Fin 8) (hx : x ∉ cov j) : (cov j).card ≤ 7 := by
    have sub : cov j ⊆ univ.erase x :=
      fun y hy => mem_erase.mpr ⟨fun h => hx (h ▸ hy), mem_univ _⟩
    have := card_le_card sub
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    exact this
  -- het lichte anker
  obtain ⟨fl, flInj, flP⟩ := light_hall pts (univ \ cov ℓ) (tri ℓ) miss6 four light.le
  obtain ⟨flT, hflT⟩ : ∃ g : Fin 8 → C, ∀ x (h : x ∈ univ \ cov ℓ), g x = fl ⟨x, h⟩ :=
    ⟨fun x => if h : x ∈ univ \ cov ℓ then fl ⟨x, h⟩ else Classical.arbitrary C,
     fun x h => by simp only [h, ↓reduceDIte]⟩
  have flMiss (x : Fin 8) (hx : x ∉ cov ℓ) : x ∉ pts (flT x) ∧ flT x ∉ tri ℓ := by
    have h : x ∈ univ \ cov ℓ := mem_sdiff.mpr ⟨mem_univ _, hx⟩
    rw [hflT x h]
    exact flP ⟨x, h⟩
  have flInj' (x y : Fin 8) (hx : x ∉ cov ℓ) (hy : y ∉ cov ℓ) (e : flT x = flT y) : x = y := by
    have h1 : x ∈ univ \ cov ℓ := mem_sdiff.mpr ⟨mem_univ _, hx⟩
    have h2 : y ∈ univ \ cov ℓ := mem_sdiff.mpr ⟨mem_univ _, hy⟩
    rw [hflT x h1, hflT y h2] at e
    exact congrArg Subtype.val (flInj e)
  -- de zware ankers: kleine SDR, buiten de tripleklassen en buiten de lichte kleur in hetzelfde punt
  have heavyEx (j : Fin 3) : ∃ g : Fin 8 → C, j ≠ ℓ →
      (∀ x, x ∉ cov j → x ∉ pts (g x) ∧ g x ∉ tri j ∧ g x ≠ flT x) ∧
      (∀ x y, x ∉ cov j → y ∉ cov j → g x = g y → x = y) := by
    by_cases hj : j = ℓ
    · exact ⟨fun _ => Classical.arbitrary C, fun h => (h hj).elim⟩
    let lst : (univ \ cov j : Finset (Fin 8)) → Finset C := fun x =>
      ((univ.filter (fun c => (x : Fin 8) ∉ pts c)) \ tri j).erase (flT x)
    have big (x : (univ \ cov j : Finset (Fin 8))) :
        Fintype.card (univ \ cov j : Finset (Fin 8)) ≤ (lst x).card := by
      have cu : (univ \ cov j).card + (cov j).card = 8 := by
        have := card_sdiff_add_card_eq_card (subset_univ (cov j))
        rwa [card_univ, Fintype.card_fin] at this
      have lo : 6 ≤ (lst x).card + (tri j).card + 1 := by
        rw [← miss6 x]
        have sub : univ.filter (fun c => (x : Fin 8) ∉ pts c) ⊆ (lst x ∪ tri j) ∪ {flT x} := by
          intro c hc
          by_cases ht : c ∈ tri j
          · exact mem_union_left _ (mem_union_right _ ht)
          · by_cases hf : c = flT x
            · exact mem_union_right _ (mem_singleton.mpr hf)
            · exact mem_union_left _ (mem_union_left _
                (mem_erase.mpr ⟨hf, mem_sdiff.mpr ⟨hc, ht⟩⟩))
        have h := (card_le_card sub).trans
          ((card_union_le _ _).trans (add_le_add (card_union_le _ _) (le_refl _)))
        rw [card_singleton] at h
        exact h
      have hp := heavy j hj
      have s := size j
      rw [Fintype.card_coe]
      omega
    obtain ⟨g', gi, gm⟩ := small_hall lst big
    refine ⟨fun x => if h : x ∈ univ \ cov j then g' ⟨x, h⟩ else Classical.arbitrary C,
      fun _ => ⟨?_, ?_⟩⟩
    · intro x hx
      have h : x ∈ univ \ cov j := mem_sdiff.mpr ⟨mem_univ _, hx⟩
      simp only [h, ↓reduceDIte]
      obtain ⟨hf, hs⟩ := mem_erase.mp (gm ⟨x, h⟩)
      obtain ⟨hmiss, ht⟩ := mem_sdiff.mp hs
      exact ⟨(mem_filter.mp hmiss).2, ht, hf⟩
    · intro x y hx hy e
      have h1 : x ∈ univ \ cov j := mem_sdiff.mpr ⟨mem_univ _, hx⟩
      have h2 : y ∈ univ \ cov j := mem_sdiff.mpr ⟨mem_univ _, hy⟩
      simp only [h1, h2, ↓reduceDIte] at e
      exact congrArg Subtype.val (gi e)
  choose gT hgT using heavyEx
  -- de kruiskleuring
  obtain ⟨col, hcol⟩ : ∃ col : Fin 3 × Fin 8 → C,
      ∀ j x, col (j, x) = if j = ℓ then flT x else gT j x :=
    ⟨fun e => if e.1 = ℓ then flT e.2 else gT e.1 e.2, fun _ _ => rfl⟩
  have colℓ (x : Fin 8) : col (ℓ, x) = flT x := by rw [hcol]; simp
  have colj (j : Fin 3) (x : Fin 8) (hj : j ≠ ℓ) : col (j, x) = gT j x := by
    rw [hcol]; simp [hj]
  -- twee zware ankers met een kruispaar in hetzelfde punt kan niet: dan was Σp ≤ 7
  have noTwo (j j' : Fin 3) (hj : j ≠ ℓ) (hj' : j' ≠ ℓ) (ne : j ≠ j') (x : Fin 8)
      (hx : x ∉ cov j) (hx' : x ∉ cov j') : False := by
    have a := le7 j x hx
    have b := le7 j' x hx'
    have sa := size j
    have sb := size j'
    have three : ({ℓ, j, j'} : Finset (Fin 3)) = univ := by
      apply eq_univ_of_card
      rw [card_insert_of_notMem (by simp [Ne.symm hj, Ne.symm hj']), card_pair ne]
      simp
    have tot := total
    rw [← three, sum_insert (by simp [Ne.symm hj, Ne.symm hj']), sum_pair ne] at tot
    omega
  -- de sterren
  obtain ⟨σ, τ, iσ, iτ, starP, starC⟩ := finish_stars pts cov col miss6 four (by
    rw [sum_congr rfl (fun j _ => size j), ← mul_sum]
    omega)
  refine ⟨col, σ, τ, ?_, ?_, ?_, iσ, iτ, starP, starC⟩
  · intro j x hx
    by_cases hj : j = ℓ
    · subst hj
      rw [colℓ]
      exact flMiss x hx
    · rw [colj j x hj]
      obtain ⟨h1, h2, -⟩ := (hgT j hj).1 x hx
      exact ⟨h1, h2⟩
  · intro j x y hx hy ne e
    by_cases hj : j = ℓ
    · subst hj
      rw [colℓ, colℓ] at e
      exact ne (flInj' x y hx hy e)
    · rw [colj j x hj, colj j y hj] at e
      exact ne ((hgT j hj).2 x y hx hy e)
  · intro j j' x hx hx' ne e
    by_cases hj : j = ℓ <;> by_cases hj' : j' = ℓ
    · exact ne (hj.trans hj'.symm)
    · subst hj
      rw [colℓ, colj j' x hj'] at e
      exact ((hgT j' hj').1 x hx').2.2 e.symm
    · subst hj'
      rw [colj j x hj, colℓ] at e
      exact ((hgT j hj).1 x hx).2.2 e
    · exact noTwo j j' hj hj' ne x hx hx'

end EFLK8CrossColours
