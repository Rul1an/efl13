module
public import EFL13.SkTwoFives
public import EFL13.SkThreeFives
public import EFL13.SkEmpty
@[expose] public section

/-! The skeleton types closed with Lemma A* and A′, for every number of triples. -/
namespace EFLSK
open Finset EFLF3

/-- Lines of at most five points, two fives and at least three quads, or three fives and at
least one quad: the line graph is 12-degenerate, whatever the number of triples. -/
theorem skeleton_types_degenerate (Q : Finset (Finset (Fin 13)))
    (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (cap : ∀ L ∈ Q, L.card ≤ 5)
    (type : ((Q.filter (fun L => L.card = 5)).card = 2 ∧ 3 ≤ (Q.filter (fun L => L.card = 4)).card) ∨
      ((Q.filter (fun L => L.card = 5)).card = 3 ∧ 1 ≤ (Q.filter (fun L => L.card = 4)).card)) :
    Degenerate 12 Q := by
  rcases type with ⟨f, q⟩ | ⟨f, q⟩
  · rcases (show (Q.filter (fun L => L.card = 4)).card = 3 ∨ (Q.filter (fun L => L.card = 4)).card = 4 ∨
        (Q.filter (fun L => L.card = 4)).card = 5 ∨ 6 ≤ (Q.filter (fun L => L.card = 4)).card by omega)
      with h | h | h | h
    · exact two_fives_three_quads Q size linear cap f h
    · exact two_fives_four_quads_all Q size linear cap f h
    · exact two_fives_five_quads Q size linear cap f h
    · exact (two_fives_six_quads_impossible linear f h).elim
  · by_cases h : (Q.filter (fun L => L.card = 4)).card ≤ 3
    · exact three_fives_quads_all Q size linear cap f ⟨q, h⟩
    · exact (three_fives_four_quads_impossible linear f (by omega)).elim

/-- The same, as a proper colouring of the lines with thirteen colours. -/
theorem skeleton_types_colour (Q : Finset (Finset (Fin 13)))
    (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (cap : ∀ L ∈ Q, L.card ≤ 5)
    (type : ((Q.filter (fun L => L.card = 5)).card = 2 ∧ 3 ≤ (Q.filter (fun L => L.card = 4)).card) ∨
      ((Q.filter (fun L => L.card = 5)).card = 3 ∧ 1 ≤ (Q.filter (fun L => L.card = 4)).card)) :
    ∃ c : ↥Q → Fin 13, ∀ L M, L ≠ M → (∃ x, x ∈ L.val ∧ x ∈ M.val) → c L ≠ c M :=
  subtype_colour (colour_of_degenerate (skeleton_types_degenerate Q size linear cap type))

end EFLSK

#check @EFLSK.skeleton_types_colour
#check @EFLSK.skeleton_types_degenerate
