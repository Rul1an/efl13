module
public import EFL13.SkLemmaA
public import EFL13.SkReps
@[expose] public section

/-! Lemma A on Claude's representatives (`certificaten-q4.md`, `skeletten.json`): every space
whose skeleton is a point permutation of one of the eight orbits with four quads, or of the
six certified orbits with three quads, is 12-degenerate when the triples fit. The seventh
three-quad orbit `{1,5,9,10}, {2,6,9,11}, {3,7,10,11}` has no certificate and is not covered. -/
namespace EFLSK
open Finset EFLF3

theorem rep_orbit_degenerate (c : Cert) (hc : c ∈ q4reps ∨ c ∈ q3reps) (Q : Finset (Finset (Fin 13)))
    (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1) (e : Fin 13 ≃ Fin 13)
    (he : (Q.filter (fun L => 4 ≤ L.card)).image (·.image e) = c.lines)
    (top : (Q.filter (fun L => L.card = 3)).card + c.lines.card ≤ 13) : Degenerate 12 Q :=
  cert_transport c (hc.elim (q4reps_check c) (q3reps_check c)) Q size linear e he top

/-- The eight orbits of two fives with four quads, one at a time (at most seven triples). -/
theorem two_fives_four_quads_orbit (c : Cert) (hc : c ∈ q4reps) (Q : Finset (Finset (Fin 13)))
    (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1) (e : Fin 13 ≃ Fin 13)
    (he : (Q.filter (fun L => 4 ≤ L.card)).image (·.image e) = c.lines)
    (triples : (Q.filter (fun L => L.card = 3)).card ≤ 7) :
    ∃ col : ↥Q → Fin 13, ∀ L M, L ≠ M → (∃ x, x ∈ L.val ∧ x ∈ M.val) → col L ≠ col M := by
  have := q4reps_card c hc
  exact subtype_colour (colour_of_degenerate
    (rep_orbit_degenerate c (Or.inl hc) Q size linear e he (by omega)))

/-- The six certified orbits of two fives with three quads (at most eight triples). -/
theorem two_fives_three_quads_certified (Q : Finset (Finset (Fin 13)))
    (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (orbit : ∃ c ∈ q3reps, ∃ e : Fin 13 ≃ Fin 13,
      (Q.filter (fun L => 4 ≤ L.card)).image (·.image e) = c.lines)
    (triples : (Q.filter (fun L => L.card = 3)).card ≤ 8) :
    ∃ col : ↥Q → Fin 13, ∀ L M, L ≠ M → (∃ x, x ∈ L.val ∧ x ∈ M.val) → col L ≠ col M := by
  obtain ⟨c, hc, e, he⟩ := orbit
  have := q3reps_card c hc
  exact subtype_colour (colour_of_degenerate
    (rep_orbit_degenerate c (Or.inr hc) Q size linear e he (by omega)))

end EFLSK

#check @EFLSK.two_fives_four_quads_orbit
#check @EFLSK.two_fives_three_quads_certified
#check @EFLSK.q4reps_lines
#check @EFLSK.q3reps_lines
