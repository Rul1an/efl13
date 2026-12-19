module
public import EFL13.Rank5Local.K8StarCapacity
public import Mathlib.Tactic
@[expose] public section

namespace EFLK8CrossColours
open Finset
variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Sterren-slotlemma: voor elke vooraf gekozen kleuring `col` van de kruisparen van de
gebruikte ankers bestaan twee injectieve sterren die in elk punt een ontbrekende klasse
nemen, onderling verschillen en de vooraf gekozen klassen mijden. -/
theorem finish_stars (pts : C → Finset (Fin 8)) (cov : Fin 3 → Finset (Fin 8))
    (col : Fin 3 × Fin 8 → C)
    (miss6 : ∀ x, (univ.filter (fun c => x ∉ pts c)).card = 6)
    (four : ∀ c, (univ.filter (fun x => x ∉ pts c)).card ≤ 4)
    (cov16 : 16 ≤ ∑ j, (cov j).card) :
    ∃ σ τ : Fin 8 → C, Function.Injective σ ∧ Function.Injective τ ∧
      (∀ x, x ∉ pts (σ x) ∧ x ∉ pts (τ x) ∧ σ x ≠ τ x) ∧
      (∀ x j, x ∉ cov j → σ x ≠ col (j, x) ∧ τ x ≠ col (j, x)) := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : C → Finset (Fin 8),
      N = fun c => univ.filter (fun x => x ∉ pts c ∧ ∀ j, x ∉ cov j → col (j, x) ≠ c) :=
    ⟨_, rfl⟩
  have memN (c : C) (x : Fin 8) :
      x ∈ N c ↔ x ∉ pts c ∧ ∀ j, x ∉ cov j → col (j, x) ≠ c := by rw [hN]; simp
  obtain ⟨cc, hcc⟩ : ∃ cc : Fin 8 → ℕ,
      cc = fun x => (univ.filter (fun j : Fin 3 => x ∈ cov j)).card := ⟨_, rfl⟩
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
    rw [dc]
    exact cov16
  have deg (x : Fin 8) : 3 + cc x ≤ (univ.filter (fun c => x ∈ N c)).card := by
    let cross := univ.filter (fun j : Fin 3 => x ∉ cov j)
    have split : cross.card + cc x = 3 := by
      rw [hcc, add_comm]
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
  obtain ⟨σ, τ, iσ, iτ, good⟩ := EFLTwoStars.stars_of_degrees N cc cap deg top sum16
  refine ⟨σ, τ, iσ, iτ, ?_, ?_⟩
  · intro x
    obtain ⟨hs, ht, d⟩ := good x
    exact ⟨((memN _ x).mp hs).1, ((memN _ x).mp ht).1, d⟩
  · intro x j hx
    obtain ⟨hs, ht, -⟩ := good x
    exact ⟨fun e => ((memN _ x).mp hs).2 j hx e.symm, fun e => ((memN _ x).mp ht).2 j hx e.symm⟩

end EFLK8CrossColours
