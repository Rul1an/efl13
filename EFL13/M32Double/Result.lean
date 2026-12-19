module
public import EFL13.M31Three.Result
public import EFL13.M32Double.Full
@[expose] public section

namespace EFLNextDec10
open Finset EFL13Geometry EFL13Completion

def afterTwo32 := afterLast31.erase (32,12,18,2,0)
def PendingTwo32 (Q : Family) :=
  (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ afterTwo32

theorem count69 : afterTwo32.length = 69 ∧ afterTwo32.Nodup ∧
    (afterTwo32.filter (fun t => t.2.2.2.2 = 1)).length = 23 := by decide +kernel

theorem reduceTwo32 (Q : Family) (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (cov : Covers Q) (cap : ∀ M ∈ Q, M.card ≤ 5) (m : PendingLast31 Q) :
    Colorable Q ∨ PendingTwo32 Q := by
  let row := (Q.card,count Q 2,count Q 3,count Q 4,count Q 5)
  by_cases eq : row = (32,12,18,2,0)
  · have h := eq
    simp only [row,Prod.mk.injEq] at h
    left
    apply EFLM32Double.profile32 Q ⟨sz,lin,cov⟩ _ h.2.1 h.2.2.2.1 h.2.2.1.le
    intro L l
    have top := cap L l
    by_contra! hi
    have pos : 0 < count Q 5 := card_pos.mpr ⟨L,mem_filter.mpr ⟨l,by omega⟩⟩
    omega
  · exact .inr ((List.mem_erase_of_ne eq).mpr m)
end EFLNextDec10

namespace Erdos19
open EFLNextDec10 EFL13Geometry EFL13Completion

theorem thirteen_after_two32
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → PendingTwo32 Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_after_last31
  intro Q sz lin cov cap mem a b small one nr
  rcases reduceTwo32 Q sz lin cov cap mem with yes | rest
  · exact yes
  · exact remaining Q sz lin cov cap rest a b small one nr
end Erdos19
