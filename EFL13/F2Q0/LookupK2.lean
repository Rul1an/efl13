module
public import EFL13.F2Q0.LookupK2P00
public import EFL13.F2Q0.LookupK2P01
public import EFL13.F2Q0.LookupK2P02
@[expose] public section

namespace EFLF2Q0
set_option maxHeartbeats 0
def lookupShards2 : List LookupShard := lookupPart200 ++ lookupPart201 ++ lookupPart202
theorem lookupShards2_ok : lookupShards2.all (lookupShardOK 2) = true := by
  simp [lookupShards2, lookupPart200_ok, lookupPart201_ok, lookupPart202_ok]
theorem lookupShards2_covers : (lookupShards2.flatMap Prod.fst) = lookupDataOptions 2 := by decide +kernel
end EFLF2Q0
