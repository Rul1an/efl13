module
public import EFL13.Outer8.Limits
@[expose] public section
namespace EFLK8KeyBudget
open EFLNextDec10 EFL13Geometry EFL13Completion
theorem rank5_le54 : ∀ t ∈ after36, t.2.2.2.2 = 1 → t.1 ≤ 54 := by decide +kernel
theorem pending_limit (Q : Family) (pending : PendingAfter36 Q) (one : count Q 5 = 1) :
    Q.card ≤ 54 := rank5_le54 _ pending one
end EFLK8KeyBudget
