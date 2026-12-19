module
public import EFL13.M33Three.QuadNineBridge4
public import EFL13.M33Three.QuadNineK056137P000
public import EFL13.M33Three.QuadNineK056137P009
public import EFL13.M33Three.QuadNineK056137P014
public import EFL13.M33Three.QuadNineK056137P019
public import EFL13.M33Three.QuadNineK056137P028
public import EFL13.M33Three.QuadNineK056137P040
public import EFL13.M33Three.QuadNineK056137P055
public import EFL13.M33Three.QuadNineK056137P070
public import EFL13.M33Three.QuadNineK056137P081
public import EFL13.M33Three.QuadNineK056137P094
public import EFL13.M33Three.QuadNineK056137P120
public import EFL13.M33Three.QuadNineK056137P131
public import EFL13.M33Three.QuadNineK056137P144
public import EFL13.M33Three.QuadNineK056137P171
public import EFL13.M33Three.QuadNineK056137P189
public import EFL13.M33Three.QuadNineK056137P203
public import EFL13.M33Three.QuadNineK056137P216
public import EFL13.M33Three.QuadNineK056137P240
public import EFL13.M33Three.QuadNineK056137P262
public import EFL13.M33Three.QuadNineK056137P282
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.K056137
open Finset LL
set_option maxHeartbeats 6200000
set_option maxRecDepth 16384
theorem lastOK : later 2 36 rs ss D 317 = true := by decide +kernel
theorem passed : pass4 2 36 rs ss D = true :=
  slabOK (by decide +kernel) (slabAdd 0 9 sub000 (slabAdd 9 5 sub009 (slabAdd 14 5 sub014 (slabAdd 19 9 sub019 (slabAdd 28 12 sub028 (slabAdd 40 15 sub040 (slabAdd 55 15 sub055 (slabAdd 70 11 sub070 (slabAdd 81 13 sub081 (slabAdd 94 26 sub094 (slabAdd 120 11 sub120 (slabAdd 131 13 sub131 (slabAdd 144 27 sub144 (slabAdd 171 18 sub171 (slabAdd 189 14 sub189 (slabAdd 203 13 sub203 (slabAdd 216 24 sub216 (slabAdd 240 22 sub240 (slabAdd 262 20 sub262 (slabAdd 282 35 sub282 lastOK))))))))))))))))))))
theorem solved : Bank4 [7, 25, 97, 138] :=
  certify4 ls ok longOK shortOK passed (by decide +kernel) (by decide +kernel) triple
end EFL13M33Three.QuadNine.Stripe3.K056137
