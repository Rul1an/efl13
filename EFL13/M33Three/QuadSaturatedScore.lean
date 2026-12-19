module
public import EFL13.M33Three.QuadWeightedCentre
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry Finset

/-- Equality in the six-point average forces the triple count, the absence
of fully outside triples, and every individual score at the same time. -/
theorem saturated_scores (k : Nat) {Q : Family} (lin : Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (many : 3*k ≤ count Q 3)
    (low : ∀ p ∈ (A ∪ B)ᶜ, degree Q p + hits (layer Q (A ∪ B)ᶜ 1) p ≤ k) :
    let O := (A ∪ B)ᶜ
    count Q 3 = 3*k ∧ layer Q O 3 = ∅ ∧
      ∀ p ∈ O, degree Q p + hits (layer Q O 1) p = k := by
  let O := (A ∪ B)ᶜ
  let score (p : Fin 13) := degree Q p + hits (layer Q O 1) p
  obtain ⟨_,_,id,osize⟩ := layer_facts lin ha hb a b meet
  change O.card = 6 at osize
  change (tri Q).card * 2 + (layer Q O 3).card =
    (∑ p ∈ O, degree Q p) + (layer Q O 1).card at id
  have sum : (∑ p ∈ O, score p) = (tri Q).card*2 + (layer Q O 3).card := by
    simp only [score,sum_add_distrib,layer_sum,Nat.mul_one]
    exact id.symm
  have cap : (∑ p ∈ O, score p) ≤ O.card * k := sum_le_card_nsmul _ _ k low
  rw [osize,sum] at cap
  change 3*k ≤ (tri Q).card at many
  refine ⟨(show (tri Q).card = 3*k by omega),card_eq_zero.mp (show (layer Q O 3).card = 0 by omega),?_⟩
  intro p hp
  change score p = k
  by_contra ne
  have lt : score p < k := by have hi : score p ≤ k := low p hp; omega
  have deficit := sum_lt_sum (s := O) (f := score) (g := fun _ => k) low ⟨p,hp,lt⟩
  rw [sum,sum_const,smul_eq_mul,osize] at deficit
  omega

theorem twelve_centre {Q : Family} (lin : Linear Q) {A B : Line} (ha : A ∈ Q) (hb : B ∈ Q)
    (a : A.card = 4) (b : B.card = 4) (meet : (A ∩ B).card = 1) (many : 12 ≤ count Q 3) :
    let O := (A ∪ B)ᶜ
    ∃ p ∈ O, 5 ≤ degree Q p + hits (layer Q O 1) p ∨
      (3 ≤ degree Q p ∧ degree Q p + hits (layer Q O 1) p = 4 ∧ hits (layer Q O 3) p = 0) := by
  let O := (A ∪ B)ᶜ
  by_cases high : ∃ p ∈ O, 5 ≤ degree Q p + hits (layer Q O 1) p
  · obtain ⟨p,hp,h⟩ := high
    exact ⟨p,hp,Or.inl h⟩
  push Not at high
  obtain ⟨_,empty,flat⟩ := saturated_scores 4 lin ha hb a b meet many (fun p hp => Nat.le_of_lt_succ (high p hp))
  obtain ⟨_,maxAB,id,osize⟩ := layer_facts lin ha hb a b meet
  change O.card = 6 at osize
  change (layer Q O 1).card ≤ 9 at maxAB
  change (tri Q).card * 2 + (layer Q O 3).card =
    (∑ p ∈ O, degree Q p) + (layer Q O 1).card at id
  change 12 ≤ (tri Q).card at many
  have existsLarge : ∃ p ∈ O, 3 ≤ degree Q p := by
    by_contra! h
    have weak : (∑ p ∈ O, degree Q p) ≤ O.card * 2 :=
      sum_le_card_nsmul _ _ 2 (fun p hp => by have := h p hp; omega)
    rw [osize] at weak
    omega
  obtain ⟨p,hp,big⟩ := existsLarge
  exact ⟨p,hp,Or.inr ⟨big,flat p hp,by rw [empty]; simp [hits]⟩⟩
end EFL13M33Three.Outside
