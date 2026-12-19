module
public import EFL13.M33Three.QuadNinePass135
public import EFL13.M33Three.QuadNinePass156
public import EFL13.M33Three.QuadNinePass567
public import EFL13.M33Three.QuadNinePass056
@[expose] public section
namespace EFL13M33Three.QuadNine
open LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open Stripe3
set_option maxRecDepth 8192
theorem bank056 : Bank3 {0,5,6} :=
  certify K056.ls K056.ok K056.indexOK K056.verified
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem bank135 : Bank3 {1,3,5} :=
  certify K135.ls K135.ok K135.indexOK K135.verified
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem bank156 : Bank3 {1,5,6} :=
  certify K156.ls K156.ok K156.indexOK K156.verified
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem bank567 : Bank3 {5,6,7} :=
  certify K567.ls K567.ok K567.indexOK K567.verified
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem Quad.nineteenThree {F : Finset Line} {L : Line}
    (S : Quad F L) (total : EFL13Geometry.count F 3 = 19) (n : (outer F L).card = 3) :
    Colorable F :=
  S.byFour3 total n bank056 bank135 bank156 bank567
end EFL13M33Three.QuadNine
