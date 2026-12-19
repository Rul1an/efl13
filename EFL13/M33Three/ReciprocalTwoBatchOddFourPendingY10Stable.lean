module
import all Mathlib.Data.List.Sort
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10StablePart000
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10StablePart001
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y10
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem stableAllJoin_32_96 : (win backs 32 64).all (Slim.stable roots) = true :=
  splitAll (i:=32) (n:=32) (m:=32) stableAll_32_64 stableAll_64_96
theorem stableAllJoin_0_96 : (win backs 0 96).all (Slim.stable roots) = true :=
  splitAll (i:=0) (n:=32) (m:=64) stableAll_0_32 stableAllJoin_32_96
theorem stableAllJoin_128_192 : (win backs 128 64).all (Slim.stable roots) = true :=
  splitAll (i:=128) (n:=32) (m:=32) stableAll_128_160 stableAll_160_192
theorem stableAllJoin_96_192 : (win backs 96 96).all (Slim.stable roots) = true :=
  splitAll (i:=96) (n:=32) (m:=64) stableAll_96_128 stableAllJoin_128_192
theorem stableAllJoin_0_192 : (win backs 0 192).all (Slim.stable roots) = true :=
  splitAll (i:=0) (n:=96) (m:=96) stableAllJoin_0_96 stableAllJoin_96_192
theorem stableAllJoin_224_288 : (win backs 224 64).all (Slim.stable roots) = true :=
  splitAll (i:=224) (n:=32) (m:=32) stableAll_224_256 stableAll_256_288
theorem stableAllJoin_192_288 : (win backs 192 96).all (Slim.stable roots) = true :=
  splitAll (i:=192) (n:=32) (m:=64) stableAll_192_224 stableAllJoin_224_288
theorem stableAllJoin_320_384 : (win backs 320 64).all (Slim.stable roots) = true :=
  splitAll (i:=320) (n:=32) (m:=32) stableAll_320_352 stableAll_352_384
theorem stableAllJoin_288_384 : (win backs 288 96).all (Slim.stable roots) = true :=
  splitAll (i:=288) (n:=32) (m:=64) stableAll_288_320 stableAllJoin_320_384
theorem stableAllJoin_192_384 : (win backs 192 192).all (Slim.stable roots) = true :=
  splitAll (i:=192) (n:=96) (m:=96) stableAllJoin_192_288 stableAllJoin_288_384
theorem stableAllJoin_0_384 : (win backs 0 384).all (Slim.stable roots) = true :=
  splitAll (i:=0) (n:=192) (m:=192) stableAllJoin_0_192 stableAllJoin_192_384
theorem stableAll : backs.all (Slim.stable roots) = true :=
  endAll (n:=384) (by decide +kernel) stableAllJoin_0_384

end EFL13M33Three.QuadNine.OddFour.Tables.Y10
