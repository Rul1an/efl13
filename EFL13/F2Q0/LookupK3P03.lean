module
public import EFL13.F2Q0.LookupDataBase
public import EFL13.Outer.Packed
@[expose] public section

namespace EFLF2Q0
open EFLOuter
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def lookupShard30300 : LookupShard := ([(8456, 64), (8512, 8), (8576, 4), (10240, 85), (10244, 16), (10256, 4)], packedWords 30 21 0x24c6d8c94b2d1e2d3a1e70bc61b7247489d38dd2638d13489d391938d1e1f189d3881b1b2751ca1db154ed8725385e21d1e4d2d247934b48fe4d2d23b934b48dd8c6c644b61ec548de493349c9c6d4)
theorem lookupShard30300_ok : lookupShardOK 3 lookupShard30300 = true := by decide +kernel

def lookupShard30301 : LookupShard := ([(10304, 1), (16384, 3003), (16386, 2448), (16392, 816), (16400, 2570), (16402, 2048)], packedWords 30 12 0x93871b124d8e1c5874b93161e4c9c4c6871e3a4c9d2cf87274b261e34791c61b7234e64e3544ed2784f934b494)
theorem lookupShard30301_ok : lookupShardOK 3 lookupShard30301 = true := by decide +kernel

def lookupShard30302 : LookupShard := ([(16408, 512), (16512, 771), (16514, 256), (16640, 170), (16642, 128), (16648, 32)], [])
theorem lookupShard30302_ok : lookupShardOK 3 lookupShard30302 = true := by decide +kernel

def lookupShard30303 : LookupShard := ([(16768, 2), (16896, 153), (16904, 16), (16912, 8), (17024, 1), (18432, 51)], [])
theorem lookupShard30303_ok : lookupShardOK 3 lookupShard30303 = true := by decide +kernel

def lookupPart303 : List LookupShard := [lookupShard30300, lookupShard30301, lookupShard30302, lookupShard30303]
theorem lookupPart303_ok : lookupPart303.all (lookupShardOK 3) = true := by
  simp [lookupPart303, lookupShard30300_ok, lookupShard30301_ok, lookupShard30302_ok, lookupShard30303_ok]
end EFLF2Q0
