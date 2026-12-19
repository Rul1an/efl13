module
public import EFL13.F2Q0.LookupK1P00
@[expose] public section

namespace EFLF2Q0
set_option maxHeartbeats 0
def lookupShards1 : List LookupShard := lookupPart100
theorem lookupShards1_ok : lookupShards1.all (lookupShardOK 1) = true := by
  simp [lookupShards1, lookupPart100_ok]
theorem lookupShards1_covers : (lookupShards1.flatMap Prod.fst) = lookupDataOptions 1 := by decide +kernel
end EFLF2Q0
