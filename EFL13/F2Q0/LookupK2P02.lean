module
public import EFL13.F2Q0.LookupDataBase
public import EFL13.Outer.Packed
@[expose] public section

namespace EFLF2Q0
open EFLOuter
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def lookupShard20200 : LookupShard := ([(8256, 2313), (8320, 1285), (8448, 204), (9216, 153), (10240, 85), (16384, 3003)], [])
theorem lookupShard20200_ok : lookupShardOK 2 lookupShard20200 = true := by decide +kernel

def lookupShard20201 : LookupShard := ([(16386, 2448), (16392, 816), (16400, 2570), (16512, 771), (16640, 170), (16896, 153)], [])
theorem lookupShard20201_ok : lookupShardOK 2 lookupShard20201 = true := by decide +kernel

def lookupShard20202 : LookupShard := ([(18432, 51), (32768, 1911), (32770, 1360), (32772, 816), (32784, 1542), (32832, 771)], [])
theorem lookupShard20202_ok : lookupShardOK 2 lookupShard20202 = true := by decide +kernel

def lookupShard20203 : LookupShard := ([(33024, 102), (33280, 85), (33792, 51)], [])
theorem lookupShard20203_ok : lookupShardOK 2 lookupShard20203 = true := by decide +kernel

def lookupPart202 : List LookupShard := [lookupShard20200, lookupShard20201, lookupShard20202, lookupShard20203]
theorem lookupPart202_ok : lookupPart202.all (lookupShardOK 2) = true := by
  simp [lookupPart202, lookupShard20200_ok, lookupShard20201_ok, lookupShard20202_ok, lookupShard20203_ok]
end EFLF2Q0
