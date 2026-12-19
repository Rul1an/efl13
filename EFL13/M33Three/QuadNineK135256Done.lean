module
public import EFL13.M33Three.QuadNineBridge4
public import EFL13.M33Three.QuadNineK135256P000
public import EFL13.M33Three.QuadNineK135256P110
public import EFL13.M33Three.QuadNineK135256P220
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.K135256
open Finset LL
set_option maxHeartbeats 6200000
set_option maxRecDepth 16384
theorem lastOK : later 1 19 rs ss D 322 = true := by decide +kernel
theorem passed : pass4 1 19 rs ss D = true :=
  slabOK (by decide +kernel) (slabAdd 0 110 sub000 (slabAdd 110 110 sub110 (slabAdd 220 102 sub220 lastOK)))
theorem solved : Bank4 [7, 25, 42, 100] :=
  certify4 ls ok longOK shortOK passed (by decide +kernel) (by decide +kernel) triple
end EFL13M33Three.QuadNine.Stripe3.K135256
