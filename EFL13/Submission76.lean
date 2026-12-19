module
public import EFL13.M36Bulk.Complete
public import EFL13.M36Census.Profile
public import EFL13.Submission77Zlo
@[expose] public section
namespace EFLNextDec10
open Finset EFL13Geometry EFL13Completion EFLM36Census
def after36 := after31.erase (36,15,21,0,0)
def PendingAfter36 (Q : Family) := (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ after36
theorem count_after36 : after36.length = 76 ∧ after36.Nodup ∧
    (after36.filter (fun t => t.2.2.2.2 = 1)).length = 25 := by decide +kernel

theorem reduce_after36 (Q : Family) (sz : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q) (cov : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (m : PendingAfter31 Q) : Colorable Q ∨ PendingAfter36 Q := by
  let row := (Q.card,count Q 2,count Q 3,count Q 4,count Q 5)
  by_cases eq : row = (36,15,21,0,0)
  · have eq' := eq
    simp only [row,Prod.mk.injEq] at eq'
    exact .inl (profile36 EFLM36Bulk.Census.complete Q ⟨sz,lin,cov⟩ cap eq'.2.1 eq'.2.2.1 eq'.2.2.2.1 eq'.2.2.2.2)
  · exact .inr ((List.mem_erase_of_ne eq).mpr m)
end EFLNextDec10

namespace Erdos19
open Finset EFL13Geometry EFL13Completion EFLNextDec10
theorem thirteen_after_m36
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → PendingAfter36 Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_after_m31_and_nonrest
  intro Q sz lin cov cap mem a b small one nr
  rcases reduce_after36 Q sz lin cov cap mem with yes | rest
  · exact yes
  · exact remaining Q sz lin cov cap rest a b small one nr
end Erdos19
