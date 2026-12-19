module
public import EFL13.F2Q0.LookupDataBase
public import EFL13.Outer.Packed
@[expose] public section

namespace EFLF2Q0
open EFLOuter
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def lookupShard30400 : LookupShard := ([(18434, 16), (18448, 2), (32768, 1911), (32770, 1360), (32772, 816), (32784, 1542)], [])
theorem lookupShard30400_ok : lookupShardOK 3 lookupShard30400 = true := by decide +kernel

def lookupShard30401 : LookupShard := ([(32786, 1024), (32788, 512), (32832, 771), (32834, 256), (33024, 102), (33026, 64)], [])
theorem lookupShard30401_ok : lookupShardOK 3 lookupShard30401 = true := by decide +kernel

def lookupShard30402 : LookupShard := ([(33028, 32), (33088, 2), (33280, 85), (33284, 16), (33296, 4), (33344, 1)], [])
theorem lookupShard30402_ok : lookupShardOK 3 lookupShard30402 = true := by decide +kernel

def lookupPart304 : List LookupShard := [lookupShard30400, lookupShard30401, lookupShard30402]
theorem lookupPart304_ok : lookupPart304.all (lookupShardOK 3) = true := by
  simp [lookupPart304, lookupShard30400_ok, lookupShard30401_ok, lookupShard30402_ok]
end EFLF2Q0
