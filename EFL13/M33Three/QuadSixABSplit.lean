module
public import EFL13.M33Three.QuadWeightedCentre
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry Finset

/-- At least two triples share an outside point, except for six triples with distinct
outside points and exactly one outside point each. -/
theorem six_ab_split {Q : Family} (lin : Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (many : 6 ≤ count Q 3) :
    let O := (A ∪ B)ᶜ
    (∃ p ∈ O, 2 ≤ degree Q p) ∨ (count Q 3 = 6 ∧ tri Q = layer Q O 1 ∧
      ∀ p ∈ O, degree Q p = 1) := by
  let O := (A ∪ B)ᶜ
  change (∃ p ∈ O, 2 ≤ degree Q p) ∨ _
  by_cases existsPoint : ∃ p ∈ O, 2 ≤ degree Q p
  · exact Or.inl existsPoint
  push Not at existsPoint
  have limit (p) (hp : p ∈ O) : degree Q p ≤ 1 := by have := existsPoint p hp; omega
  obtain ⟨_,_,ident,osize⟩ := layer_facts lin ha hb a b meet
  change O.card = 6 at osize
  change (tri Q).card * 2 + (layer Q O 3).card =
    (∑ p ∈ O, degree Q p) + (layer Q O 1).card at ident
  change 6 ≤ (tri Q).card at many
  have dcap : (∑ p ∈ O, degree Q p) ≤ 6 := by
    simpa [osize] using sum_le_card_nsmul O (degree Q) 1 limit
  have sub : layer Q O 1 ⊆ tri Q := filter_subset _ _
  have small := card_le_card sub
  refine Or.inr ⟨(show (tri Q).card = 6 by omega), (eq_of_subset_of_card_le sub (by omega)).symm, ?_⟩
  intro p hp
  by_contra bad
  have lt : degree Q p < 1 := by have := limit p hp; omega
  have deficit := sum_lt_sum limit ⟨p,hp,lt⟩
  simp only [sum_const, smul_eq_mul, Nat.mul_one,osize] at deficit
  omega

end EFL13M33Three.Outside
