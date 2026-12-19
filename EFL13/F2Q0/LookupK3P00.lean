module
public import EFL13.F2Q0.LookupDataBase
public import EFL13.Outer.Packed
@[expose] public section

namespace EFLF2Q0
open EFLOuter
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def lookupShard30000 : LookupShard := ([(2, 56784), (4, 48048), (8, 30576), (16, 60942), (18, 52224), (20, 43520)], packedWords 30 6 0x1b631b092d8d2c1e1e1e1078787842e1e4e40b8793901)
theorem lookupShard30000_ok : lookupShardOK 3 lookupShard30000 = true := by decide +kernel

def lookupShard30001 : LookupShard := ([(24, 26112), (64, 47883), (66, 39168), (72, 13056), (128, 30471), (130, 21760)], packedWords 30 2 0x1b6c1e092db1381)
theorem lookupShard30001_ok : lookupShardOK 3 lookupShard30001 = true := by decide +kernel

def lookupShard30002 : LookupShard := ([(132, 13056), (256, 57582), (258, 49344), (260, 41120), (264, 24672), (320, 40970)], packedWords 30 8 0x1b7239092dc9e01e1c9c9078763602e1c9c90b87636011b4b27092d2d8c1)
theorem lookupShard30002_ok : lookupShardOK 3 lookupShard30002 = true := by decide +kernel

def lookupShard30003 : LookupShard := ([(322, 32768), (328, 8192), (384, 24582), (386, 16384), (388, 8192), (512, 53469)], packedWords 30 31 0x2d1b318ae1c6c62ed1b318cb44ee42ed1b318be1e4e433879390be1e4e42b874b486e1d2d21f874b489b478c61f874b488e1e4e4278793908b44ee11f8793907e1e4e41b8727245e4c6e1178727244e4c6e113874b484e4e1d813874b485e4e1d8179363185e4d8c6138793905e1e4e4134b93903)
theorem lookupShard30003_ok : lookupShardOK 3 lookupShard30003 = true := by decide +kernel

def lookupPart300 : List LookupShard := [lookupShard30000, lookupShard30001, lookupShard30002, lookupShard30003]
theorem lookupPart300_ok : lookupPart300.all (lookupShardOK 3) = true := by
  simp [lookupPart300, lookupShard30000_ok, lookupShard30001_ok, lookupShard30002_ok, lookupShard30003_ok]
end EFLF2Q0
