module
public import EFL13.F2Q0.LookupK3P00
public import EFL13.F2Q0.LookupK3P01
public import EFL13.F2Q0.LookupK3P02
public import EFL13.F2Q0.LookupK3P03
public import EFL13.F2Q0.LookupK3P04
@[expose] public section

namespace EFLF2Q0
set_option maxHeartbeats 0
def lookupShards3 : List LookupShard := lookupPart300 ++ lookupPart301 ++ lookupPart302 ++ lookupPart303 ++ lookupPart304
theorem lookupShards3_ok : lookupShards3.all (lookupShardOK 3) = true := by
  simp [lookupShards3, lookupPart300_ok, lookupPart301_ok, lookupPart302_ok, lookupPart303_ok, lookupPart304_ok]
theorem lookupShards3_covers : (lookupShards3.flatMap Prod.fst) = lookupDataOptions 3 := by decide +kernel
end EFLF2Q0
