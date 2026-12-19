module
public import EFL13.F2Q0.LookupDataBase
public import EFL13.Outer.Packed
@[expose] public section

namespace EFLF2Q0
open EFLOuter
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def lookupShard40400 : LookupShard := ([(16768, 2), (16770, 0), (16896, 153), (16904, 16), (16912, 8), (16920, 0)], [])
theorem lookupShard40400_ok : lookupShardOK 4 lookupShard40400 = true := by decide +kernel

def lookupShard40401 : LookupShard := ([(17024, 1), (18432, 51), (18434, 16), (18448, 2), (18450, 0)], [])
theorem lookupShard40401_ok : lookupShardOK 4 lookupShard40401 = true := by decide +kernel

def lookupPart404 : List LookupShard := [lookupShard40400, lookupShard40401]
theorem lookupPart404_ok : lookupPart404.all (lookupShardOK 4) = true := by
  simp [lookupPart404, lookupShard40400_ok, lookupShard40401_ok]
end EFLF2Q0
