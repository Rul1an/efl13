module
public import EFL13.AnchorCapacity
public import EFL13.M20.Structuur20
public import EFL13.VijfPartities
public import EFL13.VijfAchtQuads
public import EFL13.AchtQuadsGelijkheid
public import EFL13.AnchorColour
@[expose] public section

namespace EFL13Geometry
open Finset

/-- Arithmetic signatures still needed in the low part of the outer obligation. -/
def sparseShape (m t q f : ℕ) : Prop :=
  (m ≤ 26 → 44 ≤ m + t + 2*q + 3*f) ∧
  ¬ (m = 20 ∧ f = 1 ∧ q = 5) ∧
  ¬ (m = 20 ∧ f = 2 ∧ q = 2 ∧ t = 15) ∧
  (0 < f → q ≤ 8) ∧ ¬ (f = 1 ∧ q = 8)

def SparseBounds (Q : Family) : Prop :=
  Q.card ≤ 32 → sparseShape Q.card (count Q 3) (count Q 4) (count Q 5)

theorem eight_quads_colour (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (f : count Q 5 = 1) (q : count Q 4 = 8) :
    EFL13Completion.Colorable Q := by
  obtain ⟨F,hF⟩ := card_pos.mp (show 0 < (Q.filter (fun L => L.card = 5)).card by change 0 < count Q 5; omega)
  obtain ⟨hf,cF⟩ := mem_filter.mp hF
  exact colour_of_exterior_matching hf size lin
    (fun _ hl _ hm dl dm ne => eight_quads_exterior_disjoint lin size hf cF q hl hm dl dm ne)
    (eight_quads_anchored_nonpairs lin cap hf cF f q)

theorem sparse_profile_step (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q)
    (cap : Q.card ≤ 32 → ∀ L ∈ Q, L.card ≤ 5)
    (anchor : Q.card ≤ 26 → ∃ A ∈ Q, 5 ≤ A.card) :
    EFL13Completion.Colorable Q ∨ SparseBounds Q := by
  by_cases low : Q.card ≤ 32
  · have rank := cap low
    by_cases sharp : count Q 5 = 1 ∧ count Q 4 = 8
    · exact Or.inl (eight_quads_colour Q size linear rank sharp.1 sharp.2)
    right
    intro _
    refine ⟨?_, ?_, ?_, ?_, sharp⟩
    · intro small
      obtain ⟨A, ha, lower⟩ := anchor small
      exact five_capacity size linear cover rank ⟨A, ha, by have := rank A ha; omega⟩
    · rintro ⟨hm, f, q⟩
      exact EFLLeeg15.profiel_m20_t12_q5_f1_structuur ⟨size, linear, cover⟩ rank f q (Or.inl hm)
    · rintro ⟨hm,f,q,t⟩
      exact exclude_two_five_profiles size linear cover rank f (Or.inr ⟨hm,t,q⟩)
    · intro f
      obtain ⟨F,hF⟩ := card_pos.mp (show 0 < (Q.filter (fun L => L.card = 5)).card from f)
      obtain ⟨hf,cF⟩ := mem_filter.mp hF
      exact five_at_most_eight_quads linear hf cF
  · exact Or.inr (fun h => (low h).elim)

end EFL13Geometry
