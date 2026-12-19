module
public import EFL13.F2Q0.LookupDataBase
public import EFL13.Outer.Packed
@[expose] public section

namespace EFLF2Q0
open EFLOuter
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def lookupShard10000 : LookupShard := ([(2, 56784), (4, 48048), (8, 30576), (16, 60942), (32, 56589), (64, 47883)], [])
theorem lookupShard10000_ok : lookupShardOK 1 lookupShard10000 = true := by decide +kernel

def lookupShard10001 : LookupShard := ([(128, 30471), (256, 57582), (512, 53469), (1024, 45243), (2048, 28791), (4096, 3822)], [])
theorem lookupShard10001_ok : lookupShardOK 1 lookupShard10001 = true := by decide +kernel

def lookupShard10002 : LookupShard := ([(8192, 3549), (16384, 3003), (32768, 1911)], [])
theorem lookupShard10002_ok : lookupShardOK 1 lookupShard10002 = true := by decide +kernel

def lookupPart100 : List LookupShard := [lookupShard10000, lookupShard10001, lookupShard10002]
theorem lookupPart100_ok : lookupPart100.all (lookupShardOK 1) = true := by
  simp [lookupPart100, lookupShard10000_ok, lookupShard10001_ok, lookupShard10002_ok]
end EFLF2Q0
