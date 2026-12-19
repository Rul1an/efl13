module
public import EFL13.M33Three.PaschResidues
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry Finset

/-- At the tied thresholds ten and thirteen, all six outside points carry
exactly one AB triple and two exterior triples. -/
theorem six_cells_at_pasch {Q : Family} (lin : Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) {t : Nat} (cases : t = 10 ∨ t = 13) (many : t ≤ count Q 3)
    (low : ∀ p ∈ (A ∪ B)ᶜ, 3 * (degree Q p + hits (layer Q (A ∪ B)ᶜ 1) p) ≤
      t + hits (layer Q (A ∪ B)ᶜ 3) p) :
    let O := (A ∪ B)ᶜ
    count Q 3 = t ∧ (layer Q O 3).card = 4 ∧ (layer Q O 1).card = 6 ∧
      ∀ p ∈ O, hits (layer Q O 1) p = 1 ∧ hits (layer Q O 3) p = 2 := by
  let O := (A ∪ B)ᶜ
  obtain ⟨eq,four,flat⟩ := equal_layer_degrees lin ha hb a b meet t many low
  have point (p) (hp : p ∈ O) : hits (layer Q O 1) p = 1 ∧ hits (layer Q O 3) p = 2 := by
    obtain ⟨two,sum⟩ := flat p hp
    change hits (layer Q O 3) p = _ at two
    change degree Q p + hits (layer Q O 1) p = _ at sum
    have d : hits (layer Q O 3) p = 2 := by rcases cases with rfl | rfl <;> exact two
    obtain ⟨lo,hi⟩ := pasch_counts lin ha hb a b meet hp d
    change 2 + 2*hits (layer Q O 1) p ≤ degree Q p + hits (layer Q O 1) p at lo
    change degree Q p + hits (layer Q O 1) p ≤ 3 + 2*hits (layer Q O 1) p at hi
    refine ⟨?_,d⟩
    rcases cases with rfl | rfl <;> omega
  have total := layer_sum Q O 1
  have size : O.card = 6 := (layer_facts lin ha hb a b meet).2.2.2
  rw [sum_congr rfl (fun p hp => (point p hp).1),sum_const,smul_eq_mul,size] at total
  refine ⟨eq,?_,by change (layer Q O 1).card = 6; simpa using total.symm,point⟩
  rcases cases with rfl | rfl <;> exact four
end EFL13M33Three.Outside
