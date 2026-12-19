module
public import EFL13.NextDec10.LowPending
public import EFL13.NextDec10.MiddlePending
public import EFL13.NextDec10.HighPending
@[expose] public section

namespace EFLNextDec10
open EFL13Geometry EFL13Completion

def remainingProfiles : List (Nat × Nat × Nat × Nat × Nat) :=
  lowPendingProfiles ++ middleRows ++ highPendingProfiles

def Pending80 (Q : Family) : Prop :=
  (Q.card, count Q 2, count Q 3, count Q 4, count Q 5) ∈ remainingProfiles

theorem remaining_exact : remainingProfiles.length = 80 ∧ remainingProfiles.Nodup := by
  decide +kernel

theorem fromLow {Q : Family} (h : LowPending Q) : Pending80 Q := by
  simpa only [Pending80, remainingProfiles, LowPending, MiddlePending, HighPending, List.mem_append, or_assoc] using
    (show LowPending Q ∨ MiddlePending Q ∨ HighPending Q from Or.inl h)

theorem fromMiddle {Q : Family} (h : MiddlePending Q) : Pending80 Q := by
  simpa only [Pending80, remainingProfiles, LowPending, MiddlePending, HighPending, List.mem_append, or_assoc] using
    (show LowPending Q ∨ MiddlePending Q ∨ HighPending Q from Or.inr (Or.inl h))

theorem fromHigh {Q : Family} (h : HighPending Q) : Pending80 Q := by
  simpa only [Pending80, remainingProfiles, LowPending, MiddlePending, HighPending, List.mem_append, or_assoc] using
    (show LowPending Q ∨ MiddlePending Q ∨ HighPending Q from Or.inr (Or.inr h))

end EFLNextDec10
