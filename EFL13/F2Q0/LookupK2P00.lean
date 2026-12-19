module
public import EFL13.F2Q0.LookupDataBase
public import EFL13.Outer.Packed
@[expose] public section

namespace EFLF2Q0
open EFLOuter
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def lookupShard20000 : LookupShard := ([(2, 56784), (4, 48048), (8, 30576), (16, 60942), (18, 52224), (20, 43520)], packedWords 30 1 0x38793900)
theorem lookupShard20000_ok : lookupShardOK 2 lookupShard20000 = true := by decide +kernel

def lookupShard20001 : LookupShard := ([(24, 26112), (64, 47883), (66, 39168), (72, 13056), (128, 30471), (130, 21760)], [])
theorem lookupShard20001_ok : lookupShardOK 2 lookupShard20001 = true := by decide +kernel

def lookupShard20002 : LookupShard := ([(132, 13056), (256, 57582), (258, 49344), (260, 41120), (264, 24672), (320, 40970)], [])
theorem lookupShard20002_ok : lookupShardOK 2 lookupShard20002 = true := by decide +kernel

def lookupShard20003 : LookupShard := ([(384, 24582), (512, 53469), (516, 37008), (520, 20560), (528, 49164), (576, 36873)], [])
theorem lookupShard20003_ok : lookupShardOK 2 lookupShard20003 = true := by decide +kernel

def lookupPart200 : List LookupShard := [lookupShard20000, lookupShard20001, lookupShard20002, lookupShard20003]
theorem lookupPart200_ok : lookupPart200.all (lookupShardOK 2) = true := by
  simp [lookupPart200, lookupShard20000_ok, lookupShard20001_ok, lookupShard20002_ok, lookupShard20003_ok]
end EFLF2Q0
