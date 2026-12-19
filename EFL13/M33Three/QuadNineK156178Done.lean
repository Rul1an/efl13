module
public import EFL13.M33Three.QuadNineBridge4
public import EFL13.M33Three.QuadNineK156178P000
public import EFL13.M33Three.QuadNineK156178P110
public import EFL13.M33Three.QuadNineK156178P220
public import EFL13.M33Three.QuadNineK156178P330
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.K156178
open Finset LL
set_option maxHeartbeats 6200000
set_option maxRecDepth 16384
theorem lastOK : later 1 20 rs ss D 344 = true := by decide +kernel
theorem passed : pass4 1 20 rs ss D = true :=
  slabOK (by decide +kernel) (slabAdd 0 110 sub000 (slabAdd 110 110 sub110 (slabAdd 220 110 sub220 (slabAdd 330 14 sub330 lastOK))))
theorem solved : Bank4 [7, 25, 98, 386] :=
  certify4 ls ok longOK shortOK passed (by decide +kernel) (by decide +kernel) triple
end EFL13M33Three.QuadNine.Stripe3.K156178
