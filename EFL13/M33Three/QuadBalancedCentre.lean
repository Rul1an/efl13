module
public import EFL13.M33Three.QuadSaturatedScore
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry Finset

/-- Distribute six units per triple equally over its exterior points. With two
intersecting quads there are six such points, so some point gets at least t units. -/
theorem balanced_centre {Q : Family} (lin : Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (t : Nat) (many : t ≤ count Q 3) :
    let O := (A ∪ B)ᶜ
    ∃ p ∈ O, t + hits (layer Q O 3) p ≤ 3 * (degree Q p + hits (layer Q O 1) p) := by
  let O := (A ∪ B)ᶜ
  obtain ⟨_,_,id,six⟩ := layer_facts lin ha hb a b meet
  change O.card = 6 at six
  change (tri Q).card * 2 + (layer Q O 3).card =
    (∑ p ∈ O, degree Q p) + (layer Q O 1).card at id
  change t ≤ (tri Q).card at many
  change ∃ p ∈ O, t + hits (layer Q O 3) p ≤ 3*(degree Q p + hits (layer Q O 1) p)
  by_contra! h
  have contra := sum_lt_sum_of_nonempty (s := O) (f := fun p => 3*(degree Q p + hits (layer Q O 1) p))
    (g := fun p => t + hits (layer Q O 3) p) (card_pos.mp (by omega)) h
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,layer_sum,layer_sum,sum_const,smul_eq_mul,six] at contra
  omega
end EFL13M33Three.Outside
