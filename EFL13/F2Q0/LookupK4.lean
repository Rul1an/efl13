module
public import EFL13.F2Q0.LookupK4P00
public import EFL13.F2Q0.LookupK4P01
public import EFL13.F2Q0.LookupK4P02
public import EFL13.F2Q0.LookupK4P03
public import EFL13.F2Q0.LookupK4P04
@[expose] public section

namespace EFLF2Q0
set_option maxHeartbeats 0
def lookupShards4 : List LookupShard := lookupPart400 ++ lookupPart401 ++ lookupPart402 ++ lookupPart403 ++ lookupPart404
theorem lookupShards4_ok : lookupShards4.all (lookupShardOK 4) = true := by
  simp [lookupShards4, lookupPart400_ok, lookupPart401_ok, lookupPart402_ok, lookupPart403_ok, lookupPart404_ok]
theorem lookupShards4_covers : (lookupShards4.flatMap Prod.fst) = lookupDataOptions 4 := by decide +kernel
end EFLF2Q0
