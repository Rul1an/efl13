module
public import EFL13.M33Three.QuadWeightedCentre
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry Finset

/-- At the equality threshold, if every score is at most two, every
triple meets an anchor. Thus no centre needs an OO edge in this branch. -/
theorem six_no_outside {Q : Family} (lin : Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (many : 6 ≤ count Q 3)
    (small : ∀ p ∈ (A ∪ B)ᶜ, degree Q p + hits (layer Q (A ∪ B)ᶜ 1) p ≤ 2) :
    layer Q (A ∪ B)ᶜ 3 = ∅ := by
  let O := (A ∪ B)ᶜ
  obtain ⟨_,_,id,osize⟩ := layer_facts lin ha hb a b meet
  have bound : (∑ p ∈ O, (degree Q p + hits (layer Q O 1) p)) ≤ O.card * 2 :=
    sum_le_card_nsmul _ _ 2 small
  rw [sum_add_distrib,layer_sum,Nat.mul_one] at bound
  change O.card = 6 at osize
  change (tri Q).card * 2 + (layer Q O 3).card =
    (∑ p ∈ O, degree Q p) + (layer Q O 1).card at id
  change 6 ≤ (tri Q).card at many
  apply card_eq_zero.mp
  change (layer Q O 3).card = 0
  omega
end EFL13M33Three.Outside
