module
public import EFL13.F2Q0.LookupDataBase
@[expose] public section

namespace EFLF2Q0
set_option maxHeartbeats 0
def lookupShards0 : List LookupShard := []
theorem lookupShards0_ok : lookupShards0.all (lookupShardOK 0) = true := by
  simp [lookupShards0]
theorem lookupShards0_covers : (lookupShards0.flatMap Prod.fst) = lookupDataOptions 0 := by decide +kernel
end EFLF2Q0
