module
public import EFL13.M34.SpokeResult
public import EFL13.M34NF.Level5
public import EFL13.M34Double.TwoColor
@[expose] public section

namespace EFLM34NF
open Finset EFL13Geometry EFL13M32Pairs EFLThreeFivesM25 LL

theorem upper_or_low (Q : Family) (g : EFLLeeg15.Lineair Q)
    (rk : ∀ L ∈ Q, L.card ≤ 3) (p12 : count Q 2 = 12) (t22 : count Q 3 = 22) :
    EFL13Completion.Colorable Q ∨ ∀ x, deg (P Q) x ≤ 4 := by
  by_cases low : ∀ x, deg (P Q) x ≤ 4
  · exact .inr low
  left
  have eqT : T Q = Q.filter (·.card = 3) := by
    ext L
    simp only [mem_filter]
    exact ⟨fun ⟨l,h⟩ => ⟨l,le_antisymm (rk _ l) h⟩,fun ⟨l,h⟩ => ⟨l,h.ge⟩⟩
  have num : (T Q).card = 22 := by rw [eqT]; exact t22
  have even (x : Point) : deg (P Q) x % 2 = 0 := by
    have := split_degree g rk x
    omega
  by_cases big : ∃ x, 8 ≤ deg (P Q) x
  · obtain ⟨x,h⟩ := big
    exact m34_p12_t22_with_large_hub g rk p12 t22 h
  push Not at low big
  obtain ⟨a,da⟩ := low
  have six : deg (P Q) a = 6 := by have := even a; have := big a; omega
  by_cases another : ∃ b, a ≠ b ∧ deg (P Q) b = 6
  · obtain ⟨b,ne,db⟩ := another
    exact EFL13M34Double.two_six_hubs g rk p12 (by omega) ne six db
  apply single_six normal6 g rk p12 num.le a six
  intro x ne
  have ev := even x
  have small := big x
  have nn : deg (P Q) x ≠ 6 := fun h => another ⟨x,ne.symm,h⟩
  change deg (P Q) x ≤ 4
  omega

end EFLM34NF
