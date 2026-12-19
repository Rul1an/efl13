module
public import EFL13.M33Three.QuadNineBridge4
public import EFL13.M33Three.QuadNineK135678P000
public import EFL13.M33Three.QuadNineK135678P060
public import EFL13.M33Three.QuadNineK135678P140
public import EFL13.M33Three.QuadNineK135678P249
public import EFL13.M33Three.QuadNineK135678P359
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.K135678
open Finset LL
set_option maxHeartbeats 6200000
set_option maxRecDepth 16384
theorem lastOK : later 1 30 rs ss D 373 = true := by decide +kernel
theorem passed : pass4 1 30 rs ss D = true :=
  slabOK (by decide +kernel) (slabAdd 0 60 sub000 (slabAdd 60 80 sub060 (slabAdd 140 109 sub140 (slabAdd 249 110 sub249 (slabAdd 359 14 sub359 lastOK)))))
theorem solved : Bank4 [7, 25, 42, 448] :=
  certify4 ls ok longOK shortOK passed (by decide +kernel) (by decide +kernel) triple
end EFL13M33Three.QuadNine.Stripe3.K135678
