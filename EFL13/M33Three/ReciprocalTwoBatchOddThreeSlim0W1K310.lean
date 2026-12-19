module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W1
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W1.K310
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0x1ffffffffffff
def bits : List ℕ := [(recBits% 12 0x1b379e39d89607757707466f26e96075a75a35a159559458f4f44eb4d94d549349048f48547a4764742ca2c92c52b92b82b72b22af27a27927327226b25224f0e90e80e70e50dd0d60d5),
  (recBits% 12 0x1d81d7ed7cccbcc4cc2cbfcbeb4ab39b2fb2eb289f29dd9d09cc9cb9c89c395a94e93777276a75975675275174c74a70f7076f36ee6e76e661d6065b55a658e4f64f048d4882c02bf271),
  (recBits% 12 0x1f49f48f47f43f36f34f1cf1af11f10f0cf0bf0af09f07f06f04eecee8ee4eddedced7ed1d96d75d74d6fd6dd6cd67d66cc3caaca7ca6b2db27b269d49d39ce9c693a93261c5b34ee4db),
  0x0,
  0x0]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (49 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w1 p edges 3 1 0 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W1.K310
