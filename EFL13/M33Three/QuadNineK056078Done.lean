module
public import EFL13.M33Three.QuadNineBridge4
public import EFL13.M33Three.QuadNineK056078P000
public import EFL13.M33Three.QuadNineK056078P042
public import EFL13.M33Three.QuadNineK056078P084
public import EFL13.M33Three.QuadNineK056078P126
public import EFL13.M33Three.QuadNineK056078P168
public import EFL13.M33Three.QuadNineK056078P210
public import EFL13.M33Three.QuadNineK056078P252
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.K056078
open Finset LL
set_option maxHeartbeats 6200000
set_option maxRecDepth 16384
theorem lastOK : later 3 60 rs ss D 272 = true := by decide +kernel
theorem passed : pass4 3 60 rs ss D = true :=
  slabOK (by decide +kernel) (slabAdd 0 42 sub000 (slabAdd 42 42 sub042 (slabAdd 84 42 sub084 (slabAdd 126 42 sub126 (slabAdd 168 42 sub168 (slabAdd 210 42 sub210 (slabAdd 252 20 sub252 lastOK)))))))
theorem solved : Bank4 [7, 25, 97, 385] :=
  certify4 ls ok longOK shortOK passed (by decide +kernel) (by decide +kernel) triple
end EFL13M33Three.QuadNine.Stripe3.K056078
