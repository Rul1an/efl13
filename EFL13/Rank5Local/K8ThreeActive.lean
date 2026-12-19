module
public import EFL13.Rank5Local.K8StarCapacity
public import EFL13.BKWResult
public import Mathlib.Tactic
@[expose] public section

/-! # Kruisparen bij twee ongebruikte ankers: BKW voor de drie gebruikte ankers, daarna twee sterren

Abstracte invoer: 12 klassen met hun bezette punten `pts`, en drie gebruikte ankers met
tripleklassen `tri j` en gedekte punten `cov j`. Uitvoer: kleuren `col (j,x)` op de
kruisparen van de gebruikte ankers, en sterren `σ`, `τ` voor de twee ongebruikte ankers. -/
namespace EFLK8CrossColours
open Finset

variable {C : Type*} [Fintype C] [DecidableEq C]

theorem cross_colours (pts : C → Finset (Fin 8)) (tri : Fin 3 → Finset C)
    (cov : Fin 3 → Finset (Fin 8))
    (miss6 : ∀ x, (univ.filter (fun c => x ∉ pts c)).card = 6)
    (four : ∀ c, (univ.filter (fun x => x ∉ pts c)).card ≤ 4)
    (size : ∀ j, (cov j).card = 2 * (tri j).card)
    (heavy : ∀ j, 2 ≤ (tri j).card)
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
  -- stap 1: BKW op de kruisparen van de gebruikte ankers
  obtain ⟨E, hE⟩ : ∃ E : Finset (Fin 3 × Fin 8), E = univ.filter (fun e => e.2 ∉ cov e.1) :=
    ⟨_, rfl⟩
  have memE (j : Fin 3) (x : Fin 8) : (j, x) ∈ E ↔ x ∉ cov j := by rw [hE]; simp
  obtain ⟨col, hcol, bip⟩ := BKW.list_edge_colouring E
    (fun e => (univ.filter (fun c => e.2 ∉ pts c)) \ tri e.1) (by
      rintro ⟨j, x⟩ he
      have hx : x ∉ cov j := (memE j x).mp he
      -- ankergraad ≤ 8 − |cov j|
      have dL : BKW.degL E j ≤ 8 - (cov j).card := by
        show (E.filter (fun e => e.1 = j)).card ≤ _
        have sub : E.filter (fun e => e.1 = j) ⊆ (univ \ cov j).image (fun y => (j, y)) := by
          rintro ⟨i, y⟩ h
          obtain ⟨hy, rfl⟩ := mem_filter.mp h
          exact mem_image.mpr ⟨y, mem_sdiff.mpr ⟨mem_univ _, (memE _ y).mp hy⟩, rfl⟩
        have c := card_sdiff_add_card_eq_card (subset_univ (cov j))
        rw [card_univ, Fintype.card_fin] at c
        have := (card_le_card sub).trans card_image_le
        omega
      -- puntgraad ≤ 3
      have dR : BKW.degR E x ≤ 3 := by
        show (E.filter (fun e => e.2 = x)).card ≤ 3
        have sub : E.filter (fun e => e.2 = x) ⊆ (univ : Finset (Fin 3)).image (fun i => (i, x)) := by
          rintro ⟨i, y⟩ h
          obtain ⟨-, rfl⟩ := mem_filter.mp h
          exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
        have := (card_le_card sub).trans card_image_le
        simpa using this
      -- lijst ≥ 6 − |tri j|
      have dΛ : 6 ≤ ((univ.filter (fun c => x ∉ pts c)) \ tri j).card + (tri j).card := by
        rw [← miss6 x]
        refine (card_le_card ?_).trans (card_union_le _ _)
        intro c hc
        by_cases ht : c ∈ tri j
        · exact mem_union_right _ ht
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hc, ht⟩)
      -- x ∉ cov j, dus |cov j| ≤ 7 en p_j ≤ 3
      have c7 : (cov j).card ≤ 7 := by
        have sub : cov j ⊆ univ.erase x :=
          fun y hy => mem_erase.mpr ⟨fun h => hx (h ▸ hy), mem_univ _⟩
        have := card_le_card sub
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
        exact this
      have s := size j
      have hv := heavy j
      change max (BKW.degL E j) (BKW.degR E x) ≤ ((univ.filter (fun c => x ∉ pts c)) \ tri j).card
      apply max_le <;> omega)
  have colL (j : Fin 3) (x : Fin 8) (hx : x ∉ cov j) :
      x ∉ pts (col (j, x)) ∧ col (j, x) ∉ tri j := by
    have h := hcol (j, x) ((memE j x).mpr hx)
    obtain ⟨h1, h2⟩ := mem_sdiff.mp h
    exact ⟨(mem_filter.mp h1).2, h2⟩
  -- stap 2: resterende lijsten
  obtain ⟨N, hN⟩ : ∃ N : C → Finset (Fin 8),
      N = fun c => univ.filter (fun x => x ∉ pts c ∧ ∀ j, x ∉ cov j → col (j, x) ≠ c) :=
    ⟨_, rfl⟩
  have memN (c : C) (x : Fin 8) :
      x ∈ N c ↔ x ∉ pts c ∧ ∀ j, x ∉ cov j → col (j, x) ≠ c := by rw [hN]; simp
  obtain ⟨cc, hcc⟩ : ∃ cc : Fin 8 → ℕ, cc = fun x => (univ.filter (fun j : Fin 3 => x ∈ cov j)).card :=
    ⟨_, rfl⟩
  have cap (c : C) : (N c).card ≤ 4 := by
    refine (card_le_card ?_).trans (four c)
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, ((memN c x).mp hx).1⟩
  have top (x : Fin 8) : cc x ≤ 3 := by
    rw [hcc]
    simpa using card_le_univ (univ.filter (fun j : Fin 3 => x ∈ cov j))
  have sum16 : 16 ≤ ∑ x, cc x := by
    have dc : ∑ x, cc x = ∑ j, (cov j).card := by
      rw [hcc]
      simp only [card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← card_filter, filter_mem_eq_inter, univ_inter]
    rw [dc, sum_congr rfl (fun j _ => size j), ← mul_sum]
    omega
  have deg (x : Fin 8) : 3 + cc x ≤ (univ.filter (fun c => x ∈ N c)).card := by
    let cross := univ.filter (fun j : Fin 3 => x ∉ cov j)
    have split : cross.card + cc x = 3 := by
      rw [hcc,add_comm]
      calc _ = (univ : Finset (Fin 3)).card := card_filter_add_card_filter_not _
           _ = 3 := by decide
    have sub : univ.filter (fun c => x ∉ pts c) ⊆
        univ.filter (fun c => x ∈ N c) ∪ cross.image (fun j => col (j, x)) := by
      intro c hc
      have hp := (mem_filter.mp hc).2
      by_cases all : ∀ j, x ∉ cov j → col (j, x) ≠ c
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (memN c x).mpr ⟨hp, all⟩⟩)
      · push Not at all
        obtain ⟨j, hj, e⟩ := all
        exact mem_union_right _ (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩, e⟩)
    have h := (card_le_card sub).trans (card_union_le _ _)
    rw [miss6 x] at h
    have := card_image_le (s := cross) (f := fun j => col (j, x))
    omega
  -- stap 3: twee sterren
  obtain ⟨σ, τ, iσ, iτ, good⟩ := EFLTwoStars.stars_of_degrees N cc cap deg top sum16
  refine ⟨col, σ, τ, colL, ?_, ?_, iσ, iτ, ?_, ?_⟩
  · intro j x y hx hy ne e
    exact bip (j, x) ((memE j x).mpr hx) (j, y) ((memE j y).mpr hy)
      (fun h => ne (Prod.mk.inj h).2) (Or.inl rfl) e
  · intro j j' x hx hx' ne e
    exact bip (j, x) ((memE j x).mpr hx) (j', x) ((memE j' x).mpr hx')
      (fun h => ne (Prod.mk.inj h).1) (Or.inr rfl) e
  · intro x
    obtain ⟨hs, ht, d⟩ := good x
    exact ⟨((memN _ x).mp hs).1, ((memN _ x).mp ht).1, d⟩
  · intro x j hx
    obtain ⟨hs, ht, -⟩ := good x
    exact ⟨fun e => ((memN _ x).mp hs).2 j hx e.symm, fun e => ((memN _ x).mp ht).2 j hx e.symm⟩

end EFLK8CrossColours
