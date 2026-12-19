module
public import EFL13.F2Q0.LookupDataBase
public import EFL13.Outer.Packed
@[expose] public section

namespace EFLF2Q0
open EFLOuter
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def lookupShard30100 : LookupShard := ([(516, 37008), (520, 20560), (528, 49164), (532, 32768), (536, 16384), (576, 36873)], packedWords 30 25 0x3871b181e1d2d20b871b182e1d2d2078763607e1d8d81b8763609e1d8d822d1cb247e1c6c617871b184e4c9e4179327904e4d2c9178787845e4d2c9138787844e4e4d2138763604e4e4d21787636051b4e2d092d39b011b7836092de1c81)
theorem lookupShard30100_ok : lookupShardOK 3 lookupShard30100 = true := by decide +kernel

def lookupShard30101 : LookupShard := ([(584, 4096), (640, 20485), (644, 4096), (2048, 28791), (2050, 20560), (2052, 12336)], packedWords 30 13 0x2d12f908b44be41ed12f909e1e1e11ed12f906b463c92b872724bb463c932d12f84bb463c92f878784ce1e1e12f878784a)
theorem lookupShard30101_ok : lookupShardOK 3 lookupShard30101 = true := by decide +kernel

def lookupShard30102 : LookupShard := ([(2064, 24582), (2066, 16384), (2068, 8192), (2112, 12291), (2114, 4096), (4096, 3822)], packedWords 30 18 0xb463d81ed18f608b463d81b8727247b463d826d1b3486e1c6c61ed1b3487b46cd222d1b3489b478d22b874b48bb478d22f876360cb478d232d1cb60be1d8d82f876360a)
theorem lookupShard30102_ok : lookupShardOK 3 lookupShard30102 = true := by decide +kernel

def lookupShard30103 : LookupShard := ([(4098, 3264), (4100, 2720), (4104, 1632), (4160, 2570), (4162, 2048), (4168, 512)], packedWords 30 13 0x9d39b0ee4e4e448da35c85361eb41c9d39b108de4933b853ac51e4e4e446c71ac4ee4e4e443939390fe4e4e43b939390d)
theorem lookupShard30103_ok : lookupShardOK 3 lookupShard30103 = true := by decide +kernel

def lookupPart301 : List LookupShard := [lookupShard30100, lookupShard30101, lookupShard30102, lookupShard30103]
theorem lookupPart301_ok : lookupPart301.all (lookupShardOK 3) = true := by
  simp [lookupPart301, lookupShard30100_ok, lookupShard30101_ok, lookupShard30102_ok, lookupShard30103_ok]
end EFLF2Q0
