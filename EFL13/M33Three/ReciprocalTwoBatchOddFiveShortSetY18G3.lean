module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY18G0
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY18G2
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY18
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4300_0_0_8 : part kit data 3 0 0 [5, 34, 80, 136] (win p43_0 0 8) 1496577676626844588240573268701473812127674924007423 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_0 : [[5, 34, 80, 136]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_0) (n:=8) (by decide +kernel) block4300_0_0_8) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_0Unit : (win reps4 0 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 0 1 = [[5, 34, 80, 136]] by decide +kernel]
  exact head4300_0
theorem block4300_1_0_7 : part kit data 3 0 0 [5, 40, 80, 130] (win p43_1 0 7) 1496577676626844588240573268701473812127674924007423 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_1 : [[5, 40, 80, 130]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_1) (n:=7) (by decide +kernel) block4300_1_0_7) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_1Unit : (win reps4 1 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 1 1 = [[5, 40, 80, 130]] by decide +kernel]
  exact head4300_1
theorem block4300_2_0_9 : part kit data 3 0 0 [12, 33, 80, 130] (win p43_2 0 9) 1496577676626844588240573268701473812127674924007423 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_2 : [[12, 33, 80, 130]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_2) (n:=9) (by decide +kernel) block4300_2_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_2Unit : (win reps4 2 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 2 1 = [[12, 33, 80, 130]] by decide +kernel]
  exact head4300_2
theorem book4300Join_1_3 : (win reps4 1 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head4300_1Unit head4300_2Unit
theorem book4300Join_0_3 : (win reps4 0 3).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head4300_0Unit book4300Join_1_3
theorem book4300 : (kit.heads 4).all (rowCheck kit data bundle 4 3 0 0) = true :=
  endAll (xs:=reps4) (n:=3) (by decide +kernel) book4300Join_0_3

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY18

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY18
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4210_0_0_8 : part kit data 2 1 0 [5, 34, 80, 136] (win p42_0 0 8) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_0 : [[5, 34, 80, 136]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_0) (n:=8) (by decide +kernel) block4210_0_0_8) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_0Unit : (win reps4 0 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 0 1 = [[5, 34, 80, 136]] by decide +kernel]
  exact head4210_0
theorem block4210_1_0_6 : part kit data 2 1 0 [5, 40, 80, 130] (win p42_1 0 6) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_1 : [[5, 40, 80, 130]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_1) (n:=6) (by decide +kernel) block4210_1_0_6) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_1Unit : (win reps4 1 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 1 1 = [[5, 40, 80, 130]] by decide +kernel]
  exact head4210_1
theorem block4210_2_0_8 : part kit data 2 1 0 [12, 33, 80, 130] (win p42_2 0 8) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_2 : [[12, 33, 80, 130]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_2) (n:=8) (by decide +kernel) block4210_2_0_8) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_2Unit : (win reps4 2 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 2 1 = [[12, 33, 80, 130]] by decide +kernel]
  exact head4210_2
theorem book4210Join_1_3 : (win reps4 1 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head4210_1Unit head4210_2Unit
theorem book4210Join_0_3 : (win reps4 0 3).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head4210_0Unit book4210Join_1_3
theorem book4210 : (kit.heads 4).all (rowCheck kit data bundle 4 2 1 0) = true :=
  endAll (xs:=reps4) (n:=3) (by decide +kernel) book4210Join_0_3

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY18

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY18
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4111_0_0_4 : part kit data 1 1 1 [5, 34, 80, 136] (win p41_0 0 4) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_0 : [[5, 34, 80, 136]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_0) (n:=4) (by decide +kernel) block4111_0_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_0Unit : (win reps4 0 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 0 1 = [[5, 34, 80, 136]] by decide +kernel]
  exact head4111_0
theorem block4111_1_0_3 : part kit data 1 1 1 [5, 40, 80, 130] (win p41_1 0 3) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_1 : [[5, 40, 80, 130]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_1) (n:=3) (by decide +kernel) block4111_1_0_3) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_1Unit : (win reps4 1 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 1 1 = [[5, 40, 80, 130]] by decide +kernel]
  exact head4111_1
theorem block4111_2_0_4 : part kit data 1 1 1 [12, 33, 80, 130] (win p41_2 0 4) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_2 : [[12, 33, 80, 130]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_2) (n:=4) (by decide +kernel) block4111_2_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_2Unit : (win reps4 2 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 2 1 = [[12, 33, 80, 130]] by decide +kernel]
  exact head4111_2
theorem book4111Join_1_3 : (win reps4 1 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head4111_1Unit head4111_2Unit
theorem book4111Join_0_3 : (win reps4 0 3).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head4111_0Unit book4111Join_1_3
theorem book4111 : (kit.heads 4).all (rowCheck kit data bundle 4 1 1 1) = true :=
  endAll (xs:=reps4) (n:=3) (by decide +kernel) book4111Join_0_3

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY18

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY18
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_0_0_14 : part kit data 3 1 0 [5, 10, 48] (win p33_0 0 14) 1496577676626844588240573268701473812127674924007423 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_0 : [[5, 10, 48]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_0) (n:=14) (by decide +kernel) block3310_0_0_14) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_0Unit : (win reps3 0 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 0 1 = [[5, 10, 48]] by decide +kernel]
  exact head3310_0
theorem block3310_1_0_16 : part kit data 3 1 0 [5, 24, 34] (win p33_1 0 16) 1496577676626844588240573268701473812127674924007423 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_1 : [[5, 24, 34]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_1) (n:=16) (by decide +kernel) block3310_1_0_16) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_1Unit : (win reps3 1 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 1 1 = [[5, 24, 34]] by decide +kernel]
  exact head3310_1
theorem block3310_2_0_14 : part kit data 3 1 0 [5, 24, 66] (win p33_2 0 14) 1496577676626844588240573268701473812127674924007423 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_2 : [[5, 24, 66]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_2) (n:=14) (by decide +kernel) block3310_2_0_14) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_2Unit : (win reps3 2 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 2 1 = [[5, 24, 66]] by decide +kernel]
  exact head3310_2
theorem block3310_3_0_14 : part kit data 3 1 0 [5, 34, 80] (win p33_3 0 14) 1496577676626844588240573268701473812127674924007423 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_3 : [[5, 34, 80]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_3) (n:=14) (by decide +kernel) block3310_3_0_14) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_3Unit : (win reps3 3 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 3 1 = [[5, 34, 80]] by decide +kernel]
  exact head3310_3
theorem block3310_4_0_17 : part kit data 3 1 0 [5, 40, 66] (win p33_4 0 17) 1496577676626844588240573268701473812127674924007423 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_4 : [[5, 40, 66]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_4) (n:=17) (by decide +kernel) block3310_4_0_17) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_4Unit : (win reps3 4 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 4 1 = [[5, 40, 66]] by decide +kernel]
  exact head3310_4
theorem block3310_5_0_15 : part kit data 3 1 0 [5, 40, 80] (win p33_5 0 15) 1496577676626844588240573268701473812127674924007423 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_5 : [[5, 40, 80]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_5) (n:=15) (by decide +kernel) block3310_5_0_15) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_5Unit : (win reps3 5 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 5 1 = [[5, 40, 80]] by decide +kernel]
  exact head3310_5
theorem block3310_6_0_16 : part kit data 3 1 0 [5, 40, 130] (win p33_6 0 16) 1496577676626844588240573268701473812127674924007423 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_6 : [[5, 40, 130]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_6) (n:=16) (by decide +kernel) block3310_6_0_16) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_6Unit : (win reps3 6 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 6 1 = [[5, 40, 130]] by decide +kernel]
  exact head3310_6
theorem block3310_7_0_18 : part kit data 3 1 0 [5, 66, 136] (win p33_7 0 18) 1496577676626844588240573268701473812127674924007423 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_7 : [[5, 66, 136]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_7) (n:=18) (by decide +kernel) block3310_7_0_18) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_7Unit : (win reps3 7 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 7 1 = [[5, 66, 136]] by decide +kernel]
  exact head3310_7

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY18
