module
public import EFL13.M31Three.Join
public import EFL13.M31Three.Full
@[expose] public section
namespace EFLNextDec10
open Finset EFL13Geometry EFL13Completion
theorem exact_at_most_thirty_one (Q : Family) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : Linear Q) (cov : Covers Q) (hi : Q.card ≤ 31) : Colorable Q :=
  through31_of EFLM31Three.Full.all_spaces Q sz lin cov hi

def afterLast31 := afterMixed30.erase (31,12,16,3,0)
def PendingLast31 (Q : Family) := (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ afterLast31
theorem count70 : afterLast31.length = 70 ∧ afterLast31.Nodup ∧
    (afterLast31.filter (fun t => t.2.2.2.2 = 1)).length = 23 := by decide +kernel
theorem reduceLast31 (Q : Family) (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q) (cov : Covers Q)
    (m : PendingMixed30 Q) : Colorable Q ∨ PendingLast31 Q := by
  let row := (Q.card,count Q 2,count Q 3,count Q 4,count Q 5)
  by_cases eq : row = (31,12,16,3,0)
  · have eq' := eq; simp only [row,Prod.mk.injEq] at eq'
    exact .inl (exact_at_most_thirty_one Q sz lin cov eq'.1.le)
  · exact .inr ((List.mem_erase_of_ne eq).mpr m)
end EFLNextDec10
namespace Erdos19
open EFLNextDec10 EFL13Geometry EFL13Completion
theorem thirteen_after_last31
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → PendingLast31 Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_after_mixed30
  intro Q sz lin cov cap mem a b small one nr
  rcases reduceLast31 Q sz lin cov mem with yes | rest
  · exact yes
  · exact remaining Q sz lin cov cap rest a b small one nr
end Erdos19
