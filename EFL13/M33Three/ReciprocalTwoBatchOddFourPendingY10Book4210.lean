module
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Data
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Bundle
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y10
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4210_0_0_11 : part kit data 2 1 0 [5, 10, 48, 192] (win p42_0 0 11) 91343852333181432387730302044767688728495783935 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem head4210_0 : [[5, 10, 48, 192]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_0) (n:=11) (by decide +kernel) block4210_0_0_11) (by decide +kernel) (fullFast (by decide +kernel))
theorem head4210_0Unit : (win reps4 0 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 0 1 = [[5, 10, 48, 192]] by decide +kernel]
  exact head4210_0
theorem block4210_1_0_10 : part kit data 2 1 0 [5, 18, 40, 192] (win p42_1 0 10) 91343852333181432387730302044767688728495783935 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem head4210_1 : [[5, 18, 40, 192]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_1) (n:=10) (by decide +kernel) block4210_1_0_10) (by decide +kernel) (fullFast (by decide +kernel))
theorem head4210_1Unit : (win reps4 1 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 1 1 = [[5, 18, 40, 192]] by decide +kernel]
  exact head4210_1
theorem book4210Join_0_2 : (win reps4 0 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=0) (n:=1) (m:=1) head4210_0Unit head4210_1Unit
theorem book4210 : (kit.heads 4).all (rowCheck kit data bundle 4 2 1 0) = true :=
  endAll (xs:=reps4) (n:=2) (by decide +kernel) book4210Join_0_2

end EFL13M33Three.QuadNine.OddFour.Tables.Y10
