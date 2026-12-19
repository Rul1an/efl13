module
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePendingY0Data
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePendingY0Bundle
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4300_0_0_8 : part kit data 3 0 0 [9, 18, 36, 192] (win p43_0 0 8) 226156424291633194186662080095093570025917938800079226639565593765455331327 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem head4300_0 : [[9, 18, 36, 192]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_0) (n:=8) (by decide +kernel) block4300_0_0_8) (by decide +kernel) (fullFast (by decide +kernel))
theorem head4300_0Unit : (win reps4 0 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 0 1 = [[9, 18, 36, 192]] by decide +kernel]
  exact head4300_0
theorem block4300_1_0_8 : part kit data 3 0 0 [9, 48, 192, 258] (win p43_1 0 8) 226156424291633194186662080095093570025917938800079226639565593765455331327 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem head4300_1 : [[9, 48, 192, 258]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_1) (n:=8) (by decide +kernel) block4300_1_0_8) (by decide +kernel) (fullFast (by decide +kernel))
theorem head4300_1Unit : (win reps4 1 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 1 1 = [[9, 48, 192, 258]] by decide +kernel]
  exact head4300_1
theorem book4300Join_0_2 : (win reps4 0 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=0) (n:=1) (m:=1) head4300_0Unit head4300_1Unit
theorem book4300 : (kit.heads 4).all (rowCheck kit data bundle 4 3 0 0) = true :=
  endAll (xs:=reps4) (n:=2) (by decide +kernel) book4300Join_0_2

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY0
