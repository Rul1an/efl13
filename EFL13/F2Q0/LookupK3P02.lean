module
public import EFL13.F2Q0.LookupDataBase
public import EFL13.Outer.Packed
@[expose] public section

namespace EFLF2Q0
open EFLOuter
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def lookupShard30200 : LookupShard := ([(4224, 1542), (4226, 1024), (4228, 512), (4608, 204), (4612, 128), (4616, 64)], packedWords 30 44 0xe1728d47936361136369c1cdac5385e4d8d8489dc9e0e8dd887389dc9e10e4d8d83f936360ee4d8d836c74a34ee4d8d843258e7116336392e1c79b0fd29c393b632724e8de19c3f193ad044eb1872d2c6c9cbc6366c464cd9e091e2d871d8ec5e121e9c63146db138e729cb12e4ed0e51d21e78221ed0e47879327471ac49ce9339723ce6d24d4c6366c379393914e4e4e44e1ce5c8993b136121dcad059378b1161ed0e44)
theorem lookupShard30200_ok : lookupShardOK 3 lookupShard30200 = true := by decide +kernel

def lookupShard30201 : LookupShard := ([(4672, 8), (4736, 4), (6144, 102), (6146, 64), (6148, 32), (6208, 2)], packedWords 30 63 0x24e1c6c7c62d4b2348b52d1d26c871348b52cd1b1e2d513b49e14278d9c549ce4d94d8e1e144b6c67148dc9b4361e1c6d1872d4e271a346ce932d4e3e4e34784936c8d161d3a705879c2d10e6721d4c61e78379363614e4d8d84c78e64c71eb44b158e35b121b78723b48d9b08879c2d1dcad234b939c2d453a364cb4b271b2e4c79b09c61e784719ca704c94bb4458c78b4b8736783f4ad0b4ed8e1e13a3726d0fd8c9c944b636d148de19c349cb4794c63963224e4c9c7d27893106cd8e544ec66c509ec6d15d239634748e58cd2d8db44f6327254e4d8d855cb852d472c963539393915d8e1e150b6c6713)
theorem lookupShard30201_ok : lookupShardOK 3 lookupShard30201 = true := by decide +kernel

def lookupShard30202 : LookupShard := ([(8192, 3549), (8196, 2448), (8200, 1360), (8208, 3084), (8212, 2048), (8216, 1024)], packedWords 30 10 0x1b634b387a4db058d639c48789e34793b13645ca4ed0b87b1361f486dc88b1c9b442c726d0e)
theorem lookupShard30202_ok : lookupShardOK 3 lookupShard30202 = true := by decide +kernel

def lookupShard30203 : LookupShard := ([(8256, 2313), (8264, 256), (8320, 1285), (8324, 256), (8448, 204), (8452, 128)], packedWords 30 17 0x1cb19b13d8c6c6513a4de1572e44e509d2d8ceb14bb448da1de05361bb11e37867108de19c3b25b24d1871b633f4a4cd8ed8c6c63a37924cf6339362f192ec44)
theorem lookupShard30203_ok : lookupShardOK 3 lookupShard30203 = true := by decide +kernel

def lookupPart302 : List LookupShard := [lookupShard30200, lookupShard30201, lookupShard30202, lookupShard30203]
theorem lookupPart302_ok : lookupPart302.all (lookupShardOK 3) = true := by
  simp [lookupPart302, lookupShard30200_ok, lookupShard30201_ok, lookupShard30202_ok, lookupShard30203_ok]
end EFLF2Q0
