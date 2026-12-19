module
public import EFL13.SkF3Data
public import EFL13.SkFrame
@[expose] public section

/-! Three fives and one to three quads, every number of triples: the normal form of
`cursor-f3-lean` (`EFLF3.normal_form`) and Lemma A* on the standard skeletons `std q`. -/
namespace EFLSK
open Finset EFLF3

theorem f3_lines : f3Certs_0.lines = std 1 ∧ f3Certs_1.lines = std 2 ∧ f3Certs_2.lines = std 3 := by
  decide +kernel

theorem std_cert {q : ℕ} (hq : 1 ≤ q ∧ q ≤ 3) : ∃ c : Cert, c.StarCheck ∧ c.lines = std q := by
  obtain ⟨l1, l2, l3⟩ := f3_lines
  rcases (show q = 1 ∨ q = 2 ∨ q = 3 by omega) with rfl | rfl | rfl
  exacts [⟨_, f3Certs_0_star, l1⟩, ⟨_, f3Certs_1_star, l2⟩, ⟨_, f3Certs_2_star, l3⟩]

/-- Three fives and one to three quads, every number of triples. -/
theorem three_fives_quads_all (Q : Finset (Finset (Fin 13)))
    (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (cap : ∀ L ∈ Q, L.card ≤ 5)
    (fives : (Q.filter (fun L => L.card = 5)).card = 3)
    (quads : 1 ≤ (Q.filter (fun L => L.card = 4)).card ∧ (Q.filter (fun L => L.card = 4)).card ≤ 3) :
    Degenerate 12 Q := by
  obtain ⟨e, long, mem⟩ := normal_form linear cap fives quads rfl
  obtain ⟨c, hc, hl⟩ := std_cert quads
  apply star_transport c hc Q size linear e
  rw [hl]
  ext S
  constructor
  · intro hS
    obtain ⟨L, hL, rfl⟩ := mem_image.mp hS
    exact long L (mem_filter.mp hL).1 (mem_filter.mp hL).2
  · intro hS
    obtain ⟨L, lq, rfl⟩ := mem S hS
    obtain ⟨j, hj, eq⟩ := mem_std.mp hS
    have big : 4 ≤ (L.image e).card := by
      rw [← eq]
      exact (longLine_card j (by omega)).1
    rw [card_image_of_injective _ e.injective] at big
    exact mem_image_of_mem _ (mem_filter.mpr ⟨lq, big⟩)

end EFLSK

#check @EFLSK.three_fives_quads_all
