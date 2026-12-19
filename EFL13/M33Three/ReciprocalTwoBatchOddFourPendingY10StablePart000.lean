module
import all Mathlib.Data.List.Sort
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Base
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y10
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem stableAll_0_32 : (win backs 0 32).all (Slim.stable roots) = true := by decide +kernel
theorem stableAll_32_64 : (win backs 32 32).all (Slim.stable roots) = true := by decide +kernel
theorem stableAll_64_96 : (win backs 64 32).all (Slim.stable roots) = true := by decide +kernel
theorem stableAll_96_128 : (win backs 96 32).all (Slim.stable roots) = true := by decide +kernel
theorem stableAll_128_160 : (win backs 128 32).all (Slim.stable roots) = true := by decide +kernel
theorem stableAll_160_192 : (win backs 160 32).all (Slim.stable roots) = true := by decide +kernel
theorem stableAll_192_224 : (win backs 192 32).all (Slim.stable roots) = true := by decide +kernel
theorem stableAll_224_256 : (win backs 224 32).all (Slim.stable roots) = true := by decide +kernel

end EFL13M33Three.QuadNine.OddFour.Tables.Y10
