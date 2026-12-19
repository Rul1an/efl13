module
public import EFL13.M33Three.QuadNineBridge4
public import EFL13.M33Three.QuadNineK156357P000
public import EFL13.M33Three.QuadNineK156357P110
public import EFL13.M33Three.QuadNineK156357P220
public import EFL13.M33Three.QuadNineK156357P330
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.K156357
open Finset LL
set_option maxHeartbeats 6200000
set_option maxRecDepth 16384
theorem lastOK : later 1 23 rs ss D 352 = true := by decide +kernel
theorem passed : pass4 1 23 rs ss D = true :=
  slabOK (by decide +kernel) (slabAdd 0 110 sub000 (slabAdd 110 110 sub110 (slabAdd 220 110 sub220 (slabAdd 330 22 sub330 lastOK))))
theorem solved : Bank4 [7, 25, 98, 168] :=
  certify4 ls ok longOK shortOK passed (by decide +kernel) (by decide +kernel) triple
end EFL13M33Three.QuadNine.Stripe3.K156357
