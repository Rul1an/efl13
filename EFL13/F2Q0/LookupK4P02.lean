module
public import EFL13.F2Q0.LookupDataBase
public import EFL13.Outer.Packed
@[expose] public section

namespace EFLF2Q0
open EFLOuter
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def lookupShard40200 : LookupShard := ([(4224, 1542), (4226, 1024), (4228, 512), (4608, 204), (4612, 128), (4616, 64)], packedWords 30 33 0x21c9c9e6872727961d2d2ed874b4bb21d2d2e4d2e48d9a4d393ad934e4eb0da4cda64b27276a1dc9c9ce1d26ca21ec6c67d21e789d8ed2d2e36c9939b27618e8274b4b818dc9ca8933939a58dc9ca71b6c6ca3186db24633939998dc9ca493b4b49d8ce4e6593b4b4986d393a0271e1e606d2d2e2274e4e889c7879a)
theorem lookupShard40200_ok : lookupShardOK 4 lookupShard40200 = true := by decide +kernel

def lookupShard40201 : LookupShard := ([(4672, 8), (4680, 0), (4736, 4), (4740, 0), (6144, 102), (6146, 64)], packedWords 30 37 0x1c8d9b2739e44ba31b861e6939c9cba1d8d8e0874b4ba07b1a7271e2d72912e4e4e61b6c6c9cb7853a81b9c9cc07a70e661ec69c992cd8da64b787891c8d92e472b1279a1cb4b6a872d2daf48792ed631b1bad2de1e2c93e4e4c138e5b2d93e4e4bc78b5e2d1b6c6cb52de1e2d278d8d986cd8dab362772b7186d3ad4b1e1eac6c787a54b3636961ec6c66)
theorem lookupShard40201_ok : lookupShardOK 4 lookupShard40201 = true := by decide +kernel

def lookupShard40202 : LookupShard := ([(6148, 32), (6208, 2), (6210, 0), (8192, 3549), (8196, 2448), (8200, 1360)], packedWords 30 33 0x12ed2d304e394e913ad0b661b8787986c787a6276363a12de1e274ed2b49d3b4ad268dc972a06db1b24723663b49ce4e6a932727ac9ce4e6b1b6c6cb348798e4d28d1b9a4cb4b66932d2d964d393a8639c9c9cd89de24639c9c9a4d393a4873636621cd8d9ac61b729d2d8d8e2632d2da52de1e284b7272821dc9ca2)
theorem lookupShard40202_ok : lookupShardOK 4 lookupShard40202 = true := by decide +kernel

def lookupShard40203 : LookupShard := ([(8208, 3084), (8212, 2048), (8216, 1024), (8256, 2313), (8264, 256), (8320, 1285)], [])
theorem lookupShard40203_ok : lookupShardOK 4 lookupShard40203 = true := by decide +kernel

def lookupPart402 : List LookupShard := [lookupShard40200, lookupShard40201, lookupShard40202, lookupShard40203]
theorem lookupPart402_ok : lookupPart402.all (lookupShardOK 4) = true := by
  simp [lookupPart402, lookupShard40200_ok, lookupShard40201_ok, lookupShard40202_ok, lookupShard40203_ok]
end EFLF2Q0
