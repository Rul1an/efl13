module
public import EFL13.M33Three.QuadNineBridge4
public import EFL13.M33Three.QuadNineK156378P000
public import EFL13.M33Three.QuadNineK156378P035
public import EFL13.M33Three.QuadNineK156378P114
public import EFL13.M33Three.QuadNineK156378P188
public import EFL13.M33Three.QuadNineK156378P277
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.K156378
open Finset LL
set_option maxHeartbeats 6200000
set_option maxRecDepth 16384
theorem lastOK : later 1 32 rs ss D 376 = true := by decide +kernel
theorem passed : pass4 1 32 rs ss D = true :=
  slabOK (by decide +kernel) (slabAdd 0 35 sub000 (slabAdd 35 79 sub035 (slabAdd 114 74 sub114 (slabAdd 188 89 sub188 (slabAdd 277 99 sub277 lastOK)))))
theorem solved : Bank4 [7, 25, 98, 392] :=
  certify4 ls ok longOK shortOK passed (by decide +kernel) (by decide +kernel) triple
end EFL13M33Three.QuadNine.Stripe3.K156378
