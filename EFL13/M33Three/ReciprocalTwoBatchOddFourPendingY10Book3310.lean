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

theorem block3310_0_0_30 : part kit data 3 1 0 [5, 10, 48] (win p33_0 0 30) 7588550360256754183279148073529370729071901715047420004889892225542594864082845695 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem head3310_0 : [[5, 10, 48]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_0) (n:=30) (by decide +kernel) block3310_0_0_30) (by decide +kernel) (fullFast (by decide +kernel))
theorem head3310_0Unit : (win reps3 0 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 0 1 = [[5, 10, 48]] by decide +kernel]
  exact head3310_0
theorem block3310_1_0_35 : part kit data 3 1 0 [5, 18, 40] (win p33_1 0 35) 7588550360256754183279148073529370729071901715047420004889892225542594864082845695 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem head3310_1 : [[5, 18, 40]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_1) (n:=35) (by decide +kernel) block3310_1_0_35) (by decide +kernel) (fullFast (by decide +kernel))
theorem head3310_1Unit : (win reps3 1 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 1 1 = [[5, 18, 40]] by decide +kernel]
  exact head3310_1
theorem block3310_2_0_28 : part kit data 3 1 0 [5, 18, 136] (win p33_2 0 28) 7588550360256754183279148073529370729071901715047420004889892225542594864082845695 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem head3310_2 : [[5, 18, 136]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_2) (n:=28) (by decide +kernel) block3310_2_0_28) (by decide +kernel) (fullFast (by decide +kernel))
theorem head3310_2Unit : (win reps3 2 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 2 1 = [[5, 18, 136]] by decide +kernel]
  exact head3310_2
theorem book3310Join_1_3 : (win reps3 1 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head3310_1Unit head3310_2Unit
theorem book3310Join_0_3 : (win reps3 0 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head3310_0Unit book3310Join_1_3
theorem book3310 : (kit.heads 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  endAll (xs:=reps3) (n:=3) (by decide +kernel) book3310Join_0_3

end EFL13M33Three.QuadNine.OddFour.Tables.Y10
