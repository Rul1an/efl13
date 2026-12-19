module
import all Mathlib.Data.List.Sort
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePendingY0Base
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem stableAll_0_32 : (win backs 0 32).all (Slim.stable roots) = true := by decide +kernel
theorem stableAll_32_64 : (win backs 32 32).all (Slim.stable roots) = true := by decide +kernel
theorem stableAll_64_96 : (win backs 64 32).all (Slim.stable roots) = true := by decide +kernel
theorem stableAll_96_128 : (win backs 96 32).all (Slim.stable roots) = true := by decide +kernel
theorem stableAll_128_144 : (win backs 128 16).all (Slim.stable roots) = true := by decide +kernel
theorem stableAllJoin_0_64 : (win backs 0 64).all (Slim.stable roots) = true :=
  splitAll (i:=0) (n:=32) (m:=32) stableAll_0_32 stableAll_32_64
theorem stableAllJoin_96_144 : (win backs 96 48).all (Slim.stable roots) = true :=
  splitAll (i:=96) (n:=32) (m:=16) stableAll_96_128 stableAll_128_144
theorem stableAllJoin_64_144 : (win backs 64 80).all (Slim.stable roots) = true :=
  splitAll (i:=64) (n:=32) (m:=48) stableAll_64_96 stableAllJoin_96_144
theorem stableAllJoin_0_144 : (win backs 0 144).all (Slim.stable roots) = true :=
  splitAll (i:=0) (n:=64) (m:=80) stableAllJoin_0_64 stableAllJoin_64_144
theorem stableAll : backs.all (Slim.stable roots) = true :=
  endAll (n:=144) (by decide +kernel) stableAllJoin_0_144

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY0
