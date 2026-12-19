module
import all Mathlib.Data.List.Sort
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Base
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y10
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem stableAll_256_288 : (win backs 256 32).all (Slim.stable roots) = true := by decide +kernel
theorem stableAll_288_320 : (win backs 288 32).all (Slim.stable roots) = true := by decide +kernel
theorem stableAll_320_352 : (win backs 320 32).all (Slim.stable roots) = true := by decide +kernel
theorem stableAll_352_384 : (win backs 352 32).all (Slim.stable roots) = true := by decide +kernel

end EFL13M33Three.QuadNine.OddFour.Tables.Y10
