module
public import EFL13.F2Q0.LookupDataBase
public import EFL13.Outer.Packed
@[expose] public section

namespace EFLF2Q0
open EFLOuter
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def lookupShard20100 : LookupShard := ([(640, 20485), (1024, 45243), (1026, 37008), (1032, 12336), (1040, 40970), (1152, 12291)], [])
theorem lookupShard20100_ok : lookupShardOK 2 lookupShard20100 = true := by decide +kernel

def lookupShard20101 : LookupShard := ([(2048, 28791), (2050, 20560), (2052, 12336), (2064, 24582), (2112, 12291), (4096, 3822)], [])
theorem lookupShard20101_ok : lookupShardOK 2 lookupShard20101 = true := by decide +kernel

def lookupShard20102 : LookupShard := ([(4098, 3264), (4100, 2720), (4104, 1632), (4160, 2570), (4224, 1542), (4608, 204)], [])
theorem lookupShard20102_ok : lookupShardOK 2 lookupShard20102 = true := by decide +kernel

def lookupShard20103 : LookupShard := ([(5120, 170), (6144, 102), (8192, 3549), (8196, 2448), (8200, 1360), (8208, 3084)], [])
theorem lookupShard20103_ok : lookupShardOK 2 lookupShard20103 = true := by decide +kernel

def lookupPart201 : List LookupShard := [lookupShard20100, lookupShard20101, lookupShard20102, lookupShard20103]
theorem lookupPart201_ok : lookupPart201.all (lookupShardOK 2) = true := by
  simp [lookupPart201, lookupShard20100_ok, lookupShard20101_ok, lookupShard20102_ok, lookupShard20103_ok]
end EFLF2Q0
