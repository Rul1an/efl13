module
public import EFL13.M33Three.QuadNineBridge4
public import EFL13.M33Three.QuadNineK056135P000
public import EFL13.M33Three.QuadNineK056135P036
public import EFL13.M33Three.QuadNineK056135P078
public import EFL13.M33Three.QuadNineK056135P118
public import EFL13.M33Three.QuadNineK056135P190
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.K056135
open Finset LL
set_option maxHeartbeats 6200000
set_option maxRecDepth 16384
theorem lastOK : later 2 32 rs ss D 287 = true := by decide +kernel
theorem passed : pass4 2 32 rs ss D = true :=
  slabOK (by decide +kernel) (slabAdd 0 36 sub000 (slabAdd 36 42 sub036 (slabAdd 78 40 sub078 (slabAdd 118 72 sub118 (slabAdd 190 97 sub190 lastOK)))))
theorem solved : Bank4 [7, 25, 42, 97] :=
  certify4 ls ok longOK shortOK passed (by decide +kernel) (by decide +kernel) triple
end EFL13M33Three.QuadNine.Stripe3.K056135
