module
public import EFL13.M32Double.Result
public import EFL13.M33Three.Pending24
@[expose] public section

namespace EFL13M33Three
open EFLNextDec10 EFL13Geometry EFL13Completion EFL13M33Stars
open Finset

def otherProfiles := afterTwo32.filter fun r => !(r.2.2.2.1 == 3 && r.2.2.2.2 == 0)
def sharedProfiles := afterTwo32.filter fun r => r.2.2.2.1 == 3 && r.2.2.2.2 == 0

theorem profile_counts : otherProfiles.length = 58 ∧ sharedProfiles.length = 11 ∧
    otherProfiles.Nodup ∧ sharedProfiles.Nodup ∧
    (otherProfiles.filter fun r => r.2.2.2.2 == 1).length = 23 := by decide +kernel

theorem partition_case (Q : Family) (sz : ∀ a ∈ Q, 2 ≤ a.card) (lin : Linear Q)
    (cov : Covers Q) (cap : ∀ a ∈ Q, a.card ≤ 5) (mem : PendingTwo32 Q)
    (shared : ∀ T ∈ pending24, CoreSol (decoded T)) :
    Colorable Q ∨ (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ otherProfiles := by
  by_cases shape : count Q 4 = 3 ∧ count Q 5 = 0
  · left
    apply after_24 shared Q lin cov _ shape.1
    intro L hL
    refine ⟨sz _ hL, ?_⟩
    have top := cap _ hL
    by_contra! h
    have pos : 0 < count Q 5 := card_pos.mpr ⟨L, mem_filter.mpr ⟨hL, by omega⟩⟩
    omega
  · right
    apply List.mem_filter.mpr
    by_cases q : count Q 4 = 3
    · have f : count Q 5 ≠ 0 := fun h => shape ⟨q,h⟩
      exact ⟨mem, by simp [f]⟩
    · exact ⟨mem, by simp [q]⟩

end EFL13M33Three

namespace Erdos19
open EFL13M33Three EFL13M33Stars EFLNextDec10 EFL13Geometry EFL13Completion

theorem thirteen_after_three_quad_partition
    (shared : ∀ T ∈ pending24, CoreSol (decoded T))
    (other : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) →
      (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ otherProfiles →
      ¬ additionalShortCase Q → ¬ closedExtra Q → ¬ smallPairProjection Q →
      ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_after_two32
  intro Q sz lin cov cap mem a b small one nr
  rcases partition_case Q sz lin cov cap mem shared with done | rest
  · exact done
  · exact other Q sz lin cov cap rest a b small one nr

end Erdos19
