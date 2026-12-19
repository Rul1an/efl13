module
public import EFL13.M33Three.QuadEightFlat
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry ClaudeM36 StarIso Finset

/-- At every tied threshold the residue of the triple count determines the entire
exterior degree sequence of the wholly exterior triples. -/
theorem equal_layer_degrees {Q : Family} (lin : Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (t : Nat) (many : t ≤ count Q 3)
    (low : ∀ p ∈ (A ∪ B)ᶜ, 3 * (degree Q p + hits (layer Q (A ∪ B)ᶜ 1) p) ≤
      t + hits (layer Q (A ∪ B)ᶜ 3) p) :
    let O := (A ∪ B)ᶜ
    let s := (t+2)/3
    let z := 3*s-t
    count Q 3 = t ∧ (layer Q O 3).card = 2*z ∧ ∀ p ∈ O,
      hits (layer Q O 3) p = z ∧ degree Q p + hits (layer Q O 1) p = s := by
  let O := (A ∪ B)ᶜ
  let s := (t+2)/3
  let z := 3*s-t
  obtain ⟨eq,flat⟩ := balanced_equality lin ha hb a b meet t many low
  have point (p) (hp : p ∈ O) : hits (layer Q O 3) p = z ∧ degree Q p + hits (layer Q O 1) p = s := by
    have pa : p ∉ A := fun h => (mem_compl.mp hp) (mem_union_left _ h)
    have pb : p ∉ B := fun h => (mem_compl.mp hp) (mem_union_right _ h)
    have bounds := (capacities lin ha hb a b pa pb meet.le).1
    rw [meet] at bounds
    have bound : hits (layer Q O 3) p ≤ 2 := by
      rw [(layer_types lin ha hb a b p hp).1]
      omega
    have h := flat p hp
    change 3 * (degree Q p + hits (layer Q O 1) p) = t + hits (layer Q O 3) p at h
    dsimp only [s,z]
    omega
  have total := layer_sum Q O 3
  have six : O.card = 6 := (layer_facts lin ha hb a b meet).2.2.2
  rw [sum_congr rfl (fun p hp => (point p hp).1),sum_const,smul_eq_mul,six] at total
  have number : (layer Q O 3).card = 2*z := by omega
  exact ⟨eq,number,point⟩
end EFL13M33Three.Outside
