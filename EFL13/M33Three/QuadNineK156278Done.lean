module
public import EFL13.M33Three.QuadNineBridge4
public import EFL13.M33Three.QuadNineK156278P000
public import EFL13.M33Three.QuadNineK156278P069
public import EFL13.M33Three.QuadNineK156278P179
public import EFL13.M33Three.QuadNineK156278P287
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.K156278
open Finset LL
set_option maxHeartbeats 6200000
set_option maxRecDepth 16384
theorem lastOK : later 1 28 rs ss D 372 = true := by decide +kernel
theorem passed : pass4 1 28 rs ss D = true :=
  slabOK (by decide +kernel) (slabAdd 0 69 sub000 (slabAdd 69 110 sub069 (slabAdd 179 108 sub179 (slabAdd 287 85 sub287 lastOK))))
theorem solved : Bank4 [7, 25, 98, 388] :=
  certify4 ls ok longOK shortOK passed (by decide +kernel) (by decide +kernel) triple
end EFL13M33Three.QuadNine.Stripe3.K156278
