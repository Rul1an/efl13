module
public import EFL13.M30Mixed.Full
public import EFL13.M30Mixed.Join
public import EFL13.Submission72
@[expose] public section

namespace EFLNextDec10
open Finset EFL13Geometry EFL13Completion
theorem exact_at_most_thirty (Q : Family) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : Linear Q) (cov : Covers Q) (hi : Q.card ≤ 30) : Colorable Q :=
  EFLM30Mixed.through_thirty_of EFLM30Mixed.mixed_profile Q sz lin cov hi

def afterMixed30 := afterThree29.erase (30,11,17,1,1)
def PendingMixed30 (Q : Family) := (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ afterMixed30
theorem count71 : afterMixed30.length = 71 ∧ afterMixed30.Nodup ∧
    (afterMixed30.filter (fun t => t.2.2.2.2 = 1)).length = 23 := by decide +kernel
theorem reduceMixed30 (Q : Family) (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q) (cov : Covers Q)
    (m : PendingThree29 Q) : Colorable Q ∨ PendingMixed30 Q := by
  let row := (Q.card,count Q 2,count Q 3,count Q 4,count Q 5)
  by_cases eq : row = (30,11,17,1,1)
  · have eq' := eq; simp only [row,Prod.mk.injEq] at eq'
    exact .inl (exact_at_most_thirty Q sz lin cov eq'.1.le)
  · exact .inr ((List.mem_erase_of_ne eq).mpr m)
end EFLNextDec10
namespace Erdos19
open EFLNextDec10 EFL13Geometry EFL13Completion
theorem thirteen_after_mixed30
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → PendingMixed30 Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_after_three29
  intro Q sz lin cov cap mem a b small one nr
  rcases reduceMixed30 Q sz lin cov mem with yes | rest
  · exact yes
  · exact remaining Q sz lin cov cap rest a b small one nr
end Erdos19
