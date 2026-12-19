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

theorem block3220_0_0_34 : part kit data 2 2 0 [5, 10, 48] (win p32_0 0 34) 91343852333181432387730302044767688728495783935 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem head3220_0 : [[5, 10, 48]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_0) (n:=34) (by decide +kernel) block3220_0_0_34) (by decide +kernel) (fullFast (by decide +kernel))
theorem head3220_0Unit : (win reps3 0 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 0 1 = [[5, 10, 48]] by decide +kernel]
  exact head3220_0
theorem block3220_1_0_32 : part kit data 2 2 0 [5, 18, 40] (win p32_1 0 32) 91343852333181432387730302044767688728495783935 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem head3220_1 : [[5, 18, 40]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_1) (n:=32) (by decide +kernel) block3220_1_0_32) (by decide +kernel) (fullFast (by decide +kernel))
theorem head3220_1Unit : (win reps3 1 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 1 1 = [[5, 18, 40]] by decide +kernel]
  exact head3220_1
theorem block3220_2_0_36 : part kit data 2 2 0 [5, 18, 136] (win p32_2 0 36) 91343852333181432387730302044767688728495783935 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem head3220_2 : [[5, 18, 136]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_2) (n:=36) (by decide +kernel) block3220_2_0_36) (by decide +kernel) (fullFast (by decide +kernel))
theorem head3220_2Unit : (win reps3 2 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 2 1 = [[5, 18, 136]] by decide +kernel]
  exact head3220_2
theorem book3220Join_1_3 : (win reps3 1 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head3220_1Unit head3220_2Unit
theorem book3220Join_0_3 : (win reps3 0 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head3220_0Unit book3220Join_1_3
theorem book3220 : (kit.heads 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  endAll (xs:=reps3) (n:=3) (by decide +kernel) book3220Join_0_3

end EFL13M33Three.QuadNine.OddFour.Tables.Y10
