module
public import EFL13.SkFrame
@[expose] public section

/-! Two fives and four quads (LEMMA.md, section 3). -/
namespace EFLSK
open Finset EFLF3

/-- Every space with two fives, four quads and at most seven triples is 12-degenerate. -/
theorem two_fives_four_quads_degenerate (Q : Finset (Finset (Fin 13)))
    (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (cap : ∀ L ∈ Q, L.card ≤ 5)
    (fives : (Q.filter (fun L => L.card = 5)).card = 2)
    (quads : (Q.filter (fun L => L.card = 4)).card = 4)
    (triples : (Q.filter (fun L => L.card = 3)).card ≤ 7) : Degenerate 12 Q := by
  obtain ⟨e, c, hc, skel, h6⟩ := q4_skeleton linear cap fives quads
  exact cert_transport c (nfCerts_check c hc) Q size linear e skel (by omega)

/-- Two fives, four quads, at most seven triples: thirteen colours suffice. -/
theorem two_fives_four_quads (Q : Finset (Finset (Fin 13)))
    (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (cap : ∀ L ∈ Q, L.card ≤ 5)
    (fives : (Q.filter (fun L => L.card = 5)).card = 2)
    (quads : (Q.filter (fun L => L.card = 4)).card = 4)
    (triples : (Q.filter (fun L => L.card = 3)).card ≤ 7) :
    ∃ c : ↥Q → Fin 13, ∀ L M, L ≠ M → (∃ x, x ∈ L.val ∧ x ∈ M.val) → c L ≠ c M :=
  subtype_colour (colour_of_degenerate
    (two_fives_four_quads_degenerate Q size linear cap fives quads triples))

end EFLSK

#check @EFLSK.two_fives_four_quads
#check @EFLSK.two_fives_four_quads_degenerate
