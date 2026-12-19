module
public import EFL13.BKWResult
public import Mathlib.Tactic
@[expose] public section

namespace EFLTwoStars
open Finset

variable {X C : Type*} [Fintype X] [DecidableEq X] [DecidableEq C]

/-- Van `two_factor` naar twee injectieve sterren: kleur de gekozen kanten met BKW en palet
`Fin 2`. In elk punt krijgt de ene kant kleur 0 (ster σ) en de andere kleur 1 (ster τ). -/
theorem stars_of_two_factor (adj : X → Finset C) (g : X → Fin 2 → C)
    (gadj : ∀ x i, g x i ∈ adj x) (distinct : ∀ x, g x 0 ≠ g x 1)
    (cap : ∀ c, (univ.filter (fun p : X × Fin 2 => g p.1 p.2 = c)).card ≤ 2) :
    ∃ σ τ : X → C, Function.Injective σ ∧ Function.Injective τ ∧
      ∀ x, σ x ∈ adj x ∧ τ x ∈ adj x ∧ σ x ≠ τ x := by
  classical
  let E : Finset (X × C) := (univ : Finset (X × Fin 2)).image (fun p => (p.1, g p.1 p.2))
  have memE (x : X) (i : Fin 2) : (x, g x i) ∈ E := mem_image.mpr ⟨(x, i), mem_univ _, rfl⟩
  -- graden in de gekozen deelgraaf
  have degL2 (x : X) : BKW.degL E x ≤ 2 := by
    show (E.filter (fun e => e.1 = x)).card ≤ 2
    have sub : E.filter (fun e => e.1 = x) ⊆ {(x, g x 0), (x, g x 1)} := by
      intro e he
      obtain ⟨he, hx⟩ := mem_filter.mp he
      obtain ⟨⟨y, i⟩, _, rfl⟩ := mem_image.mp he
      change y = x at hx
      subst hx
      fin_cases i <;> simp
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
  have degR2 (c : C) : BKW.degR E c ≤ 2 := by
    show (E.filter (fun e => e.2 = c)).card ≤ 2
    have sub : E.filter (fun e => e.2 = c) ⊆
        (univ.filter (fun p : X × Fin 2 => g p.1 p.2 = c)).image (fun p => (p.1, g p.1 p.2)) := by
      intro e he
      obtain ⟨he, hc⟩ := mem_filter.mp he
      obtain ⟨p, _, rfl⟩ := mem_image.mp he
      exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, hc⟩, rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans (cap c))
  -- BKW met lijsten Fin 2
  obtain ⟨col, -, bip⟩ := BKW.list_edge_colouring E (fun _ => (univ : Finset (Fin 2)))
    (by
      intro e _
      simp only [card_univ, Fintype.card_fin]
      exact max_le (degL2 e.1) (degR2 e.2))
  have split (x : X) : (col (x, g x 0) = 0 ∧ col (x, g x 1) = 1) ∨
      (col (x, g x 0) = 1 ∧ col (x, g x 1) = 0) := by
    have ne : (x, g x 0) ≠ (x, g x 1) := fun h => distinct x (Prod.mk.inj h).2
    have d := bip _ (memE x 0) _ (memE x 1) ne (Or.inl rfl)
    have aux : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
    exact aux _ _ d
  -- de twee sterren
  obtain ⟨σ, hσ⟩ : ∃ σ : X → C, ∀ x, σ x = if col (x, g x 0) = 0 then g x 0 else g x 1 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : X → C, ∀ x, τ x = if col (x, g x 0) = 0 then g x 1 else g x 0 :=
    ⟨_, fun _ => rfl⟩
  have colσ (x : X) : col (x, σ x) = 0 ∧ (x, σ x) ∈ E := by
    rcases split x with ⟨h0, _⟩ | ⟨h0, h1⟩
    · have hs : σ x = g x 0 := by rw [hσ]; simp [h0]
      rw [hs]; exact ⟨h0, memE x 0⟩
    · have hs : σ x = g x 1 := by rw [hσ]; simp [h0]
      rw [hs]; exact ⟨h1, memE x 1⟩
  have colτ (x : X) : col (x, τ x) = 1 ∧ (x, τ x) ∈ E := by
    rcases split x with ⟨h0, h1⟩ | ⟨h0, _⟩
    · have ht : τ x = g x 1 := by rw [hτ]; simp [h0]
      rw [ht]; exact ⟨h1, memE x 1⟩
    · have ht : τ x = g x 0 := by rw [hτ]; simp [h0]
      rw [ht]; exact ⟨h0, memE x 0⟩
  refine ⟨σ, τ, ?_, ?_, fun x => ⟨?_, ?_, ?_⟩⟩
  · intro x y h
    by_contra hxy
    obtain ⟨cx, mx⟩ := colσ x
    obtain ⟨cy, my⟩ := colσ y
    have ne : (x, σ x) ≠ (y, σ y) := fun e => hxy (Prod.mk.inj e).1
    exact bip _ mx _ my ne (Or.inr h) (cx.trans cy.symm)
  · intro x y h
    by_contra hxy
    obtain ⟨cx, mx⟩ := colτ x
    obtain ⟨cy, my⟩ := colτ y
    have ne : (x, τ x) ≠ (y, τ y) := fun e => hxy (Prod.mk.inj e).1
    exact bip _ mx _ my ne (Or.inr h) (cx.trans cy.symm)
  · rw [hσ]; split <;> exact gadj _ _
  · rw [hτ]; split <;> exact gadj _ _
  · rw [hσ, hτ]
    split
    · exact distinct x
    · exact (distinct x).symm

end EFLTwoStars
