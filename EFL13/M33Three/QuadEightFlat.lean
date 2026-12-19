module
public import EFL13.M33Three.QuadBalancedCentre
public import EFL13.M33Three.QuadLayerTypes
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry ClaudeM36 StarIso Finset

/-- Equality in the weighted six-point average gives an equation at every point. -/
theorem balanced_equality {Q : Family} (lin : Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (t : Nat) (many : t ≤ count Q 3)
    (low : ∀ p ∈ (A ∪ B)ᶜ, 3 * (degree Q p + hits (layer Q (A ∪ B)ᶜ 1) p) ≤
      t + hits (layer Q (A ∪ B)ᶜ 3) p) :
    let O := (A ∪ B)ᶜ
    count Q 3 = t ∧ ∀ p ∈ O, 3 * (degree Q p + hits (layer Q O 1) p) = t + hits (layer Q O 3) p := by
  let O := (A ∪ B)ᶜ
  obtain ⟨_,_,id,six⟩ := layer_facts lin ha hb a b meet
  change O.card = 6 at six
  change (tri Q).card * 2 + (layer Q O 3).card =
    (∑ p ∈ O, degree Q p) + (layer Q O 1).card at id
  change t ≤ (tri Q).card at many
  let f := fun p => 3 * (degree Q p + hits (layer Q O 1) p)
  let g := fun p => t + hits (layer Q O 3) p
  have cmp (rel : (∑ p ∈ O, f p) ≤ ∑ p ∈ O, g p) : (tri Q).card ≤ t := by
    dsimp only [f,g] at rel
    rw [← mul_sum,sum_add_distrib,sum_add_distrib,layer_sum,layer_sum,sum_const,smul_eq_mul,six] at rel
    omega
  have exactCount := Nat.le_antisymm (cmp (sum_le_sum low)) many
  refine ⟨exactCount,?_⟩
  intro p hp
  by_contra ne
  have lt : f p < g p := lt_of_le_of_ne (low p hp) ne
  have rel := sum_lt_sum (s := O) (f := f) (g := g) low ⟨p,hp,lt⟩
  dsimp only [f,g] at rel
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,layer_sum,layer_sum,sum_const,smul_eq_mul,six] at rel
  omega

/-- If eight triples do not already yield the nine-unit centre, the two outside
triples partition the six outside points, all of original score three. -/
theorem eight_flat {Q : Family} (lin : Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (many : 8 ≤ count Q 3)
    (low : ∀ p ∈ (A ∪ B)ᶜ, 3 * (degree Q p + hits (layer Q (A ∪ B)ᶜ 1) p) ≤
      8 + hits (layer Q (A ∪ B)ᶜ 3) p) :
    let O := (A ∪ B)ᶜ
    count Q 3 = 8 ∧ (layer Q O 3).card = 2 ∧ ∀ p ∈ O,
      hits (layer Q O 3) p = 1 ∧ degree Q p + hits (layer Q O 1) p = 3 := by
  let O := (A ∪ B)ᶜ
  obtain ⟨countEq,eq⟩ := balanced_equality lin ha hb a b meet 8 many low
  have point (p) (hp : p ∈ O) : hits (layer Q O 3) p = 1 ∧ degree Q p + hits (layer Q O 1) p = 3 := by
    have pa : p ∉ A := fun h => (mem_compl.mp hp) (mem_union_left _ h)
    have pb : p ∉ B := fun h => (mem_compl.mp hp) (mem_union_right _ h)
    have bounds := (capacities lin ha hb a b pa pb meet.le).1
    rw [meet] at bounds
    have hit := (layer_types lin ha hb a b p hp).1
    have h := eq p hp
    change 3 * (degree Q p + hits (layer Q O 1) p) = 8 + hits (layer Q O 3) p at h
    change hits (layer Q O 3) p = _ at hit
    omega
  have total := layer_sum Q O 3
  have six : O.card = 6 := (layer_facts lin ha hb a b meet).2.2.2
  rw [sum_congr rfl (fun p hp => (point p hp).1),sum_const,smul_eq_mul,six] at total
  have two : (layer Q O 3).card = 2 := by omega
  exact ⟨countEq,two,point⟩
end EFL13M33Three.Outside
