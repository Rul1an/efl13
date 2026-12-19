module
public import EFL13.F2Q0.LookupDataBase
public import EFL13.Outer.Packed
@[expose] public section

namespace EFLF2Q0
open EFLOuter
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def lookupShard40300 : LookupShard := ([(8324, 256), (8448, 204), (8452, 128), (8456, 64), (8512, 8), (8520, 0)], [])
theorem lookupShard40300_ok : lookupShardOK 4 lookupShard40300 = true := by decide +kernel

def lookupShard40301 : LookupShard := ([(8576, 4), (8580, 0), (10240, 85), (10244, 16), (10256, 4), (10260, 0)], [])
theorem lookupShard40301_ok : lookupShardOK 4 lookupShard40301 = true := by decide +kernel

def lookupShard40302 : LookupShard := ([(10304, 1), (16384, 3003), (16386, 2448), (16392, 816), (16400, 2570), (16402, 2048)], [])
theorem lookupShard40302_ok : lookupShardOK 4 lookupShard40302 = true := by decide +kernel

def lookupShard40303 : LookupShard := ([(16408, 512), (16512, 771), (16514, 256), (16640, 170), (16642, 128), (16648, 32)], [])
theorem lookupShard40303_ok : lookupShardOK 4 lookupShard40303 = true := by decide +kernel

def lookupPart403 : List LookupShard := [lookupShard40300, lookupShard40301, lookupShard40302, lookupShard40303]
theorem lookupPart403_ok : lookupPart403.all (lookupShardOK 4) = true := by
  simp [lookupPart403, lookupShard40300_ok, lookupShard40301_ok, lookupShard40302_ok, lookupShard40303_ok]
end EFLF2Q0
