module
public import EFL13.M33Three.QuadLayerTypes
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry Finset

/-- Each AB incidence contributes once in addition to the ordinary triple degree. -/
theorem threshold_centre (k : Nat) {Q : Family} (lin : Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (many : 3*k < count Q 3) :
    ∃ p ∈ (A ∪ B)ᶜ, k+1 ≤ degree Q p + hits (layer Q (A ∪ B)ᶜ 1) p := by
  let O := (A ∪ B)ᶜ
  obtain ⟨_,_,ident,osize⟩ := layer_facts lin ha hb a b meet
  change O.card = 6 at osize
  change (tri Q).card * 2 + (layer Q O 3).card =
    (∑ p ∈ O, degree Q p) + (layer Q O 1).card at ident
  change 3*k < (tri Q).card at many
  by_contra! h
  have bound : (∑ p ∈ O, (degree Q p + hits (layer Q O 1) p)) ≤ O.card * k := by
    apply sum_le_card_nsmul
    exact fun p hp => Nat.le_of_lt_succ (h p hp)
  rw [sum_add_distrib,layer_sum,Nat.mul_one,osize] at bound
  omega

end EFL13M33Three.Outside
