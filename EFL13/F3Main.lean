module
public import EFL13.F3NormalForm
public import EFL13.F3Fives
@[expose] public section

/-! Three fives and one to three quads on thirteen points: the line intersection graph is
12-degenerate, hence the lines have a proper colouring with thirteen colours. -/
namespace EFLF3
open Finset

/-- Degeneracy pulls back along a permutation of the points. -/
theorem degenerate_transport {n : ℕ} (e : Fin 13 ≃ Fin 13) {Q : Fam}
    (h : Degenerate n (Q.image (·.image e))) : Degenerate n Q := by
  have inj : Function.Injective (fun L : Finset (Fin 13) => L.image e) := image_injective e.injective
  intro S sub non
  obtain ⟨L', hl', small⟩ := h (S.image (·.image e)) (image_subset_image sub) (non.image _)
  obtain ⟨L, hl, rfl⟩ := mem_image.mp hl'
  refine ⟨L, hl, le_trans ?_ small⟩
  rw [← card_image_of_injective _ inj]
  apply card_le_card
  intro M' hm'
  obtain ⟨M, hm, rfl⟩ := mem_image.mp hm'
  obtain ⟨ms, ne, ⟨x, hx⟩⟩ := mem_filter.mp hm
  obtain ⟨xl, xm⟩ := mem_inter.mp hx
  exact mem_filter.mpr ⟨mem_image_of_mem _ ms, fun eq => ne (inj eq),
    ⟨e x, mem_inter.mpr ⟨mem_image_of_mem _ xl, mem_image_of_mem _ xm⟩⟩⟩

/-- Twelve-degeneracy; completeness of the space is not needed. -/
theorem three_fives_with_quad_degenerate (Q : Finset (Finset (Fin 13)))
    (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (cap : ∀ L ∈ Q, L.card ≤ 5)
    (fives : (Q.filter (fun L => L.card = 5)).card = 3)
    (quads : 1 ≤ (Q.filter (fun L => L.card = 4)).card ∧ (Q.filter (fun L => L.card = 4)).card ≤ 3)
    (budget : (Q.filter (fun L => L.card = 3)).card + (Q.filter (fun L => L.card = 4)).card + 3 ≤ 13) :
    Degenerate 12 Q := by
  obtain ⟨e, long, mem⟩ := normal_form linear cap fives quads rfl
  apply degenerate_transport e
  have inj : Function.Injective (fun L : Finset (Fin 13) => L.image e) := image_injective e.injective
  have card (L : Finset (Fin 13)) : (L.image e).card = L.card := card_image_of_injective _ e.injective
  apply standard_degenerate (q := (Q.filter (fun L => L.card = 4)).card)
  · intro L' hl' M' hm' ne
    obtain ⟨L, hl, rfl⟩ := mem_image.mp hl'
    obtain ⟨M, hm, rfl⟩ := mem_image.mp hm'
    rw [← image_inter _ _ e.injective, card]
    exact linear L hl M hm (fun eq => ne (congrArg _ eq))
  · intro S hS
    obtain ⟨L, hl, rfl⟩ := mem S hS
    exact mem_image_of_mem _ hl
  · omega
  · intro L' hl'
    obtain ⟨L, hl, rfl⟩ := mem_image.mp hl'
    rw [card]
    exact size L hl
  · intro L' hl' big
    obtain ⟨L, hl, rfl⟩ := mem_image.mp hl'
    exact long L hl (by rwa [card] at big)
  · have sub : (Q.image (·.image e)).filter (fun L => 3 ≤ L.card) ⊆
        (Q.filter (fun L => 3 ≤ L.card)).image (·.image e) := by
      intro L' hl'
      obtain ⟨hm, big⟩ := mem_filter.mp hl'
      obtain ⟨L, hl, rfl⟩ := mem_image.mp hm
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hl, by rwa [card] at big⟩)
    have split : Q.filter (fun L => 3 ≤ L.card) ⊆ Q.filter (fun L => L.card = 3) ∪
        Q.filter (fun L => L.card = 4) ∪ Q.filter (fun L => L.card = 5) := by
      intro L hl
      obtain ⟨m, big⟩ := mem_filter.mp hl
      have := cap L m
      rcases (show L.card = 3 ∨ L.card = 4 ∨ L.card = 5 by omega) with h | h | h <;> simp [m, h]
    have := (card_le_card sub).trans card_image_le
    have := card_le_card split
    have := card_union_le (Q.filter (fun L => L.card = 3) ∪ Q.filter (fun L => L.card = 4))
      (Q.filter (fun L => L.card = 5))
    have := card_union_le (Q.filter (fun L => L.card = 3)) (Q.filter (fun L => L.card = 4))
    omega

/-- Three fives, one to three quads and at most thirteen lines of size at least three:
the lines of a thirteen-point linear space have a proper colouring with thirteen colours. -/
theorem three_fives_with_quad (Q : Finset (Finset (Fin 13)))
    (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (_complete : ∀ x y : Fin 13, x ≠ y → ∃ L ∈ Q, x ∈ L ∧ y ∈ L)
    (cap : ∀ L ∈ Q, L.card ≤ 5)
    (fives : (Q.filter (fun L => L.card = 5)).card = 3)
    (quads : 1 ≤ (Q.filter (fun L => L.card = 4)).card ∧ (Q.filter (fun L => L.card = 4)).card ≤ 3)
    (budget : (Q.filter (fun L => L.card = 3)).card + (Q.filter (fun L => L.card = 4)).card + 3 ≤ 13) :
    ∃ c : ↥Q → Fin 13, ∀ L M, L ≠ M → (∃ x, x ∈ L.val ∧ x ∈ M.val) → c L ≠ c M := by
  exact subtype_colour (colour_of_degenerate
    (three_fives_with_quad_degenerate Q size linear cap fives quads budget))

end EFLF3

#check @EFLF3.three_fives_with_quad
#check @EFLF3.three_fives_with_quad_degenerate
#check @EFLF3.four_fives_impossible
#check @EFLF3.three_fives_max
#check @EFLF3.colour_of_degenerate
