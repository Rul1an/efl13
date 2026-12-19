module
public import EFL13.M33Three.QuadBalancedLayers
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry ClaudeM36 StarIso Finset

/-- At the sharp seven-triple threshold, every exterior point belongs to two
wholly exterior triples, one mixed triple and no single-exterior triple. -/
theorem seven_flat {Q : Family} (lin : Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (many : 7 ≤ count Q 3)
    (low : ∀ p ∈ (A ∪ B)ᶜ, 3 * (degree Q p + hits (layer Q (A ∪ B)ᶜ 1) p) ≤
      7 + hits (layer Q (A ∪ B)ᶜ 3) p) :
    let O := (A ∪ B)ᶜ
    count Q 3 = 7 ∧ (layer Q O 3).card = 4 ∧ layer Q O 1 = ∅ ∧
      ∀ p ∈ O, hits (layer Q O 3) p = 2 ∧ degree Q p = 3 := by
  let O := (A ∪ B)ᶜ
  obtain ⟨eq,four,flat⟩ := equal_layer_degrees lin ha hb a b meet 7 many low
  have bypoint (p) (hp : p ∈ O) : hits (layer Q O 3) p = 2 ∧ degree Q p = 3 ∧ hits (layer Q O 1) p = 0 := by
    obtain ⟨oo,sc⟩ := flat p hp
    change hits (layer Q O 3) p = 2 at oo
    change degree Q p + hits (layer Q O 1) p = 3 at sc
    obtain ⟨out,ab⟩ := layer_types lin ha hb a b p hp
    have pa : p ∉ A := fun h => (mem_compl.mp hp) (mem_union_left _ h)
    have pb : p ∉ B := fun h => (mem_compl.mp hp) (mem_union_right _ h)
    have total := (capacities lin ha hb a b pa pb meet.le).2.2.2.2
    have oo' := out.symm.trans oo
    have z : hits (layer Q O 1) p = 0 := by
      change tdeg Q p + hits (layer Q O 1) p = 3 at sc
      change hits (layer Q O 1) p = _ at ab
      omega
    exact ⟨oo,by omega,z⟩
  have total := layer_sum Q O 1
  rw [sum_congr rfl (fun p hp => (bypoint p hp).2.2),sum_const_zero] at total
  refine ⟨eq,four,card_eq_zero.mp (show (layer Q O 1).card = 0 by simpa using total.symm),fun p hp => ⟨(bypoint p hp).1,(bypoint p hp).2.1⟩⟩
end EFL13M33Three.Outside
