module
public import EFL13.M33Three.QuadBalancedLayers
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry ClaudeM36 StarIso Finset

/-- Two wholly exterior triples through a point consume four of the other five
exterior points. This determines the number of single-exterior triples at a tie. -/
theorem pasch_counts {Q : Family} (lin : Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) {p : Fin 13} (hp : p ∈ (A ∪ B)ᶜ)
    (two : hits (layer Q (A ∪ B)ᶜ 3) p = 2) :
    let O := (A ∪ B)ᶜ
    let h := hits (layer Q O 1) p
    2 + 2*h ≤ degree Q p + h ∧ degree Q p + h ≤ 3 + 2*h := by
  let O := (A ∪ B)ᶜ
  have pa : p ∉ A := fun h => (mem_compl.mp hp) (mem_union_left _ h)
  have pb : p ∉ B := fun h => (mem_compl.mp hp) (mem_union_right _ h)
  have bounds := capacities lin ha hb a b pa pb meet.le
  have cap := bounds.1
  rw [meet] at cap
  obtain ⟨outer,anchor⟩ := layer_types lin ha hb a b p hp
  have count := bounds.2.2.2.2
  dsimp only
  rw [anchor]
  change 2 + 2*_ ≤ tdeg Q p + _ ∧ tdeg Q p + _ ≤ 3 + 2*_
  omega

/-- With sixteen or more triples the weighted centre gains one unit. The
otherwise forced twelve AB triples exceed the nine anchor cells. -/
theorem sixteen_centre {Q : Family} (lin : Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (many : 16 ≤ count Q 3) :
    let O := (A ∪ B)ᶜ
    ∃ p ∈ O, 17 + hits (layer Q O 3) p ≤ 3 * (degree Q p + hits (layer Q O 1) p) := by
  let O := (A ∪ B)ᶜ
  change ∃ p ∈ O, 17 + hits (layer Q O 3) p ≤ 3 * (degree Q p + hits (layer Q O 1) p)
  by_contra! no
  have low (p) (hp : p ∈ O) : 3 * (degree Q p + hits (layer Q O 1) p) ≤ 16 + hits (layer Q O 3) p := by
    have := no p hp
    omega
  obtain ⟨_,_,flat⟩ := equal_layer_degrees lin ha hb a b meet 16 many low
  have point (p) (hp : p ∈ O) : 2 ≤ hits (layer Q O 1) p := by
    obtain ⟨two,six⟩ := flat p hp
    change hits (layer Q O 3) p = 2 at two
    change degree Q p + hits (layer Q O 1) p = 6 at six
    have bound := (pasch_counts lin ha hb a b meet hp two).2
    change degree Q p + hits (layer Q O 1) p ≤ 3 + 2*hits (layer Q O 1) p at bound
    omega
  have bound := sum_le_sum point
  rw [sum_const,layer_sum,smul_eq_mul] at bound
  obtain ⟨_,maxAB,_,size⟩ := layer_facts lin ha hb a b meet
  change O.card = 6 at size
  change (layer Q O 1).card ≤ 9 at maxAB
  omega
end EFL13M33Three.Outside
