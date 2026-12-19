module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY6G2
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY6G10
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section
set_option Elab.async false

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_8_0_25 : part kit data 3 1 0 [9, 18, 96] (win p33_8 0 25) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_8 : [[9, 18, 96]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_8) (n:=25) (by decide +kernel) block3310_8_0_25) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_8Unit : (win reps3 8 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 8 1 = [[9, 18, 96]] by decide +kernel]
  exact head3310_8
theorem block3310_9_0_25 : part kit data 3 1 0 [9, 18, 160] (win p33_9 0 25) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_9 : [[9, 18, 160]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_9) (n:=25) (by decide +kernel) block3310_9_0_25) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_9Unit : (win reps3 9 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 9 1 = [[9, 18, 160]] by decide +kernel]
  exact head3310_9
theorem block3310_10_0_26 : part kit data 3 1 0 [9, 20, 66] (win p33_10 0 26) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_10 : [[9, 20, 66]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_10) (n:=26) (by decide +kernel) block3310_10_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_10Unit : (win reps3 10 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 10 1 = [[9, 20, 66]] by decide +kernel]
  exact head3310_10
theorem block3310_11_0_21 : part kit data 3 1 0 [9, 20, 96] (win p33_11 0 21) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_11 : [[9, 20, 96]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_11) (n:=21) (by decide +kernel) block3310_11_0_21) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_11Unit : (win reps3 11 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 11 1 = [[9, 20, 96]] by decide +kernel]
  exact head3310_11
theorem block3310_12_0_26 : part kit data 3 1 0 [9, 20, 160] (win p33_12 0 26) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_12 : [[9, 20, 160]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_12) (n:=26) (by decide +kernel) block3310_12_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_12Unit : (win reps3 12 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 12 1 = [[9, 20, 160]] by decide +kernel]
  exact head3310_12
theorem block3310_13_0_26 : part kit data 3 1 0 [9, 20, 192] (win p33_13 0 26) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_13 : [[9, 20, 192]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_13) (n:=26) (by decide +kernel) block3310_13_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_13Unit : (win reps3 13 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 13 1 = [[9, 20, 192]] by decide +kernel]
  exact head3310_13
theorem block3310_14_0_27 : part kit data 3 1 0 [9, 20, 258] (win p33_14 0 27) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_14 : [[9, 20, 258]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_14) (n:=27) (by decide +kernel) block3310_14_0_27) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_14Unit : (win reps3 14 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 14 1 = [[9, 20, 258]] by decide +kernel]
  exact head3310_14
theorem block3310_15_0_26 : part kit data 3 1 0 [9, 66, 144] (win p33_15 0 26) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_15 : [[9, 66, 144]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_15) (n:=26) (by decide +kernel) block3310_15_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_15Unit : (win reps3 15 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 15 1 = [[9, 66, 144]] by decide +kernel]
  exact head3310_15

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_16_0_24 : part kit data 3 1 0 [9, 68, 144] (win p33_16 0 24) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_16 : [[9, 68, 144]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_16) (n:=24) (by decide +kernel) block3310_16_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_16Unit : (win reps3 16 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 16 1 = [[9, 68, 144]] by decide +kernel]
  exact head3310_16
theorem block3310_17_0_22 : part kit data 3 1 0 [9, 68, 258] (win p33_17 0 22) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_17 : [[9, 68, 258]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_17) (n:=22) (by decide +kernel) block3310_17_0_22) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_17Unit : (win reps3 17 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 17 1 = [[9, 68, 258]] by decide +kernel]
  exact head3310_17
theorem block3310_18_0_21 : part kit data 3 1 0 [9, 80, 160] (win p33_18 0 21) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_18 : [[9, 80, 160]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_18) (n:=21) (by decide +kernel) block3310_18_0_21) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_18Unit : (win reps3 18 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 18 1 = [[9, 80, 160]] by decide +kernel]
  exact head3310_18
theorem block3310_19_0_26 : part kit data 3 1 0 [9, 80, 258] (win p33_19 0 26) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_19 : [[9, 80, 258]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_19) (n:=26) (by decide +kernel) block3310_19_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_19Unit : (win reps3 19 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 19 1 = [[9, 80, 258]] by decide +kernel]
  exact head3310_19
theorem block3310_20_0_24 : part kit data 3 1 0 [9, 144, 258] (win p33_20 0 24) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_20 : [[9, 144, 258]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_20) (n:=24) (by decide +kernel) block3310_20_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_20Unit : (win reps3 20 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 20 1 = [[9, 144, 258]] by decide +kernel]
  exact head3310_20
theorem block3310_21_0_23 : part kit data 3 1 0 [9, 192, 258] (win p33_21 0 23) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_21 : [[9, 192, 258]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_21) (n:=23) (by decide +kernel) block3310_21_0_23) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_21Unit : (win reps3 21 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 21 1 = [[9, 192, 258]] by decide +kernel]
  exact head3310_21
theorem block3310_22_0_24 : part kit data 3 1 0 [12, 80, 160] (win p33_22 0 24) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_22 : [[12, 80, 160]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_22) (n:=24) (by decide +kernel) block3310_22_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_22Unit : (win reps3 22 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 22 1 = [[12, 80, 160]] by decide +kernel]
  exact head3310_22
theorem block3310_23_0_25 : part kit data 3 1 0 [12, 80, 257] (win p33_23 0 25) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_23 : [[12, 80, 257]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_23) (n:=25) (by decide +kernel) block3310_23_0_25) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_23Unit : (win reps3 23 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 23 1 = [[12, 80, 257]] by decide +kernel]
  exact head3310_23

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_24_0_25 : part kit data 3 1 0 [12, 144, 257] (win p33_24 0 25) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_24 : [[12, 144, 257]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_24) (n:=25) (by decide +kernel) block3310_24_0_25) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_24Unit : (win reps3 24 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 24 1 = [[12, 144, 257]] by decide +kernel]
  exact head3310_24
theorem block3310_25_0_24 : part kit data 3 1 0 [12, 192, 257] (win p33_25 0 24) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_25 : [[12, 192, 257]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_25) (n:=24) (by decide +kernel) block3310_25_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_25Unit : (win reps3 25 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 25 1 = [[12, 192, 257]] by decide +kernel]
  exact head3310_25
theorem block3310_26_0_23 : part kit data 3 1 0 [24, 96, 257] (win p33_26 0 23) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_26 : [[24, 96, 257]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_26) (n:=23) (by decide +kernel) block3310_26_0_23) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_26Unit : (win reps3 26 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 26 1 = [[24, 96, 257]] by decide +kernel]
  exact head3310_26
theorem block3310_27_0_26 : part kit data 3 1 0 [24, 160, 257] (win p33_27 0 26) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_27 : [[24, 160, 257]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_27) (n:=26) (by decide +kernel) block3310_27_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_27Unit : (win reps3 27 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 27 1 = [[24, 160, 257]] by decide +kernel]
  exact head3310_27

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book3310Join_1_3 : (win reps3 1 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head3310_1Unit head3310_2Unit
theorem book3310Join_0_3 : (win reps3 0 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head3310_0Unit book3310Join_1_3
theorem book3310Join_3_5 : (win reps3 3 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=3) (n:=1) (m:=1) head3310_3Unit head3310_4Unit
theorem book3310Join_5_7 : (win reps3 5 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=5) (n:=1) (m:=1) head3310_5Unit head3310_6Unit
theorem book3310Join_3_7 : (win reps3 3 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=3) (n:=2) (m:=2) book3310Join_3_5 book3310Join_5_7
theorem book3310Join_0_7 : (win reps3 0 7).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=0) (n:=3) (m:=4) book3310Join_0_3 book3310Join_3_7
theorem book3310Join_8_10 : (win reps3 8 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=8) (n:=1) (m:=1) head3310_8Unit head3310_9Unit
theorem book3310Join_7_10 : (win reps3 7 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=7) (n:=1) (m:=2) head3310_7Unit book3310Join_8_10
theorem book3310Join_10_12 : (win reps3 10 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=10) (n:=1) (m:=1) head3310_10Unit head3310_11Unit
theorem book3310Join_12_14 : (win reps3 12 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=12) (n:=1) (m:=1) head3310_12Unit head3310_13Unit
theorem book3310Join_10_14 : (win reps3 10 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=10) (n:=2) (m:=2) book3310Join_10_12 book3310Join_12_14
theorem book3310Join_7_14 : (win reps3 7 7).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=7) (n:=3) (m:=4) book3310Join_7_10 book3310Join_10_14
theorem book3310Join_0_14 : (win reps3 0 14).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=0) (n:=7) (m:=7) book3310Join_0_7 book3310Join_7_14
theorem book3310Join_15_17 : (win reps3 15 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=15) (n:=1) (m:=1) head3310_15Unit head3310_16Unit
theorem book3310Join_14_17 : (win reps3 14 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=14) (n:=1) (m:=2) head3310_14Unit book3310Join_15_17
theorem book3310Join_17_19 : (win reps3 17 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=17) (n:=1) (m:=1) head3310_17Unit head3310_18Unit
theorem book3310Join_19_21 : (win reps3 19 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=19) (n:=1) (m:=1) head3310_19Unit head3310_20Unit
theorem book3310Join_17_21 : (win reps3 17 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=17) (n:=2) (m:=2) book3310Join_17_19 book3310Join_19_21
theorem book3310Join_14_21 : (win reps3 14 7).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=14) (n:=3) (m:=4) book3310Join_14_17 book3310Join_17_21
theorem book3310Join_22_24 : (win reps3 22 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=22) (n:=1) (m:=1) head3310_22Unit head3310_23Unit
theorem book3310Join_21_24 : (win reps3 21 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=21) (n:=1) (m:=2) head3310_21Unit book3310Join_22_24
theorem book3310Join_24_26 : (win reps3 24 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=24) (n:=1) (m:=1) head3310_24Unit head3310_25Unit
theorem book3310Join_26_28 : (win reps3 26 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=26) (n:=1) (m:=1) head3310_26Unit head3310_27Unit
theorem book3310Join_24_28 : (win reps3 24 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=24) (n:=2) (m:=2) book3310Join_24_26 book3310Join_26_28
theorem book3310Join_21_28 : (win reps3 21 7).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=21) (n:=3) (m:=4) book3310Join_21_24 book3310Join_24_28
theorem book3310Join_14_28 : (win reps3 14 14).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=14) (n:=7) (m:=7) book3310Join_14_21 book3310Join_21_28
theorem book3310Join_0_28 : (win reps3 0 28).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=0) (n:=14) (m:=14) book3310Join_0_14 book3310Join_14_28
theorem book3310 : (kit.heads 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  endAll (xs:=reps3) (n:=28) (by decide +kernel) book3310Join_0_28

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_0_0_30 : part kit data 2 2 0 [5, 10, 80] (win p32_0 0 30) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_0 : [[5, 10, 80]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_0) (n:=30) (by decide +kernel) block3220_0_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_0Unit : (win reps3 0 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 0 1 = [[5, 10, 80]] by decide +kernel]
  exact head3220_0
theorem block3220_1_0_29 : part kit data 2 2 0 [5, 10, 144] (win p32_1 0 29) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_1 : [[5, 10, 144]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_1) (n:=29) (by decide +kernel) block3220_1_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_1Unit : (win reps3 1 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 1 1 = [[5, 10, 144]] by decide +kernel]
  exact head3220_1
theorem block3220_2_0_36 : part kit data 2 2 0 [5, 10, 192] (win p32_2 0 36) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_2 : [[5, 10, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_2) (n:=36) (by decide +kernel) block3220_2_0_36) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_2Unit : (win reps3 2 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 2 1 = [[5, 10, 192]] by decide +kernel]
  exact head3220_2
theorem block3220_3_0_29 : part kit data 2 2 0 [5, 24, 96] (win p32_3 0 29) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_3 : [[5, 24, 96]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_3) (n:=29) (by decide +kernel) block3220_3_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_3Unit : (win reps3 3 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 3 1 = [[5, 24, 96]] by decide +kernel]
  exact head3220_3
theorem block3220_4_0_34 : part kit data 2 2 0 [5, 24, 160] (win p32_4 0 34) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_4 : [[5, 24, 160]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_4) (n:=34) (by decide +kernel) block3220_4_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_4Unit : (win reps3 4 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 4 1 = [[5, 24, 160]] by decide +kernel]
  exact head3220_4
theorem block3220_5_0_31 : part kit data 2 2 0 [5, 24, 258] (win p32_5 0 31) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_5 : [[5, 24, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_5) (n:=31) (by decide +kernel) block3220_5_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_5Unit : (win reps3 5 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 5 1 = [[5, 24, 258]] by decide +kernel]
  exact head3220_5
theorem block3220_6_0_30 : part kit data 2 2 0 [5, 136, 258] (win p32_6 0 30) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_6 : [[5, 136, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_6) (n:=30) (by decide +kernel) block3220_6_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_6Unit : (win reps3 6 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 6 1 = [[5, 136, 258]] by decide +kernel]
  exact head3220_6
theorem block3220_7_0_31 : part kit data 2 2 0 [9, 18, 36] (win p32_7 0 31) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_7 : [[9, 18, 36]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_7) (n:=31) (by decide +kernel) block3220_7_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_7Unit : (win reps3 7 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 7 1 = [[9, 18, 36]] by decide +kernel]
  exact head3220_7

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_8_0_32 : part kit data 2 2 0 [9, 18, 96] (win p32_8 0 32) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_8 : [[9, 18, 96]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_8) (n:=32) (by decide +kernel) block3220_8_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_8Unit : (win reps3 8 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 8 1 = [[9, 18, 96]] by decide +kernel]
  exact head3220_8
theorem block3220_9_0_31 : part kit data 2 2 0 [9, 18, 160] (win p32_9 0 31) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_9 : [[9, 18, 160]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_9) (n:=31) (by decide +kernel) block3220_9_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_9Unit : (win reps3 9 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 9 1 = [[9, 18, 160]] by decide +kernel]
  exact head3220_9
theorem block3220_10_0_30 : part kit data 2 2 0 [9, 20, 66] (win p32_10 0 30) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_10 : [[9, 20, 66]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_10) (n:=30) (by decide +kernel) block3220_10_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_10Unit : (win reps3 10 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 10 1 = [[9, 20, 66]] by decide +kernel]
  exact head3220_10
theorem block3220_11_0_30 : part kit data 2 2 0 [9, 20, 96] (win p32_11 0 30) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_11 : [[9, 20, 96]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_11) (n:=30) (by decide +kernel) block3220_11_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_11Unit : (win reps3 11 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 11 1 = [[9, 20, 96]] by decide +kernel]
  exact head3220_11
theorem block3220_12_0_29 : part kit data 2 2 0 [9, 20, 160] (win p32_12 0 29) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_12 : [[9, 20, 160]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_12) (n:=29) (by decide +kernel) block3220_12_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_12Unit : (win reps3 12 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 12 1 = [[9, 20, 160]] by decide +kernel]
  exact head3220_12
theorem block3220_13_0_33 : part kit data 2 2 0 [9, 20, 192] (win p32_13 0 33) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_13 : [[9, 20, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_13) (n:=33) (by decide +kernel) block3220_13_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_13Unit : (win reps3 13 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 13 1 = [[9, 20, 192]] by decide +kernel]
  exact head3220_13
theorem block3220_14_0_25 : part kit data 2 2 0 [9, 20, 258] (win p32_14 0 25) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_14 : [[9, 20, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_14) (n:=25) (by decide +kernel) block3220_14_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_14Unit : (win reps3 14 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 14 1 = [[9, 20, 258]] by decide +kernel]
  exact head3220_14
theorem block3220_15_0_27 : part kit data 2 2 0 [9, 66, 144] (win p32_15 0 27) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_15 : [[9, 66, 144]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_15) (n:=27) (by decide +kernel) block3220_15_0_27) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_15Unit : (win reps3 15 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 15 1 = [[9, 66, 144]] by decide +kernel]
  exact head3220_15

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_16_0_34 : part kit data 2 2 0 [9, 68, 144] (win p32_16 0 34) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_16 : [[9, 68, 144]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_16) (n:=34) (by decide +kernel) block3220_16_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_16Unit : (win reps3 16 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 16 1 = [[9, 68, 144]] by decide +kernel]
  exact head3220_16
theorem block3220_17_0_35 : part kit data 2 2 0 [9, 68, 258] (win p32_17 0 35) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_17 : [[9, 68, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_17) (n:=35) (by decide +kernel) block3220_17_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_17Unit : (win reps3 17 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 17 1 = [[9, 68, 258]] by decide +kernel]
  exact head3220_17
theorem block3220_18_0_36 : part kit data 2 2 0 [9, 80, 160] (win p32_18 0 36) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_18 : [[9, 80, 160]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_18) (n:=36) (by decide +kernel) block3220_18_0_36) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_18Unit : (win reps3 18 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 18 1 = [[9, 80, 160]] by decide +kernel]
  exact head3220_18
theorem block3220_19_0_29 : part kit data 2 2 0 [9, 80, 258] (win p32_19 0 29) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_19 : [[9, 80, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_19) (n:=29) (by decide +kernel) block3220_19_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_19Unit : (win reps3 19 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 19 1 = [[9, 80, 258]] by decide +kernel]
  exact head3220_19
theorem block3220_20_0_28 : part kit data 2 2 0 [9, 144, 258] (win p32_20 0 28) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_20 : [[9, 144, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_20) (n:=28) (by decide +kernel) block3220_20_0_28) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_20Unit : (win reps3 20 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 20 1 = [[9, 144, 258]] by decide +kernel]
  exact head3220_20
theorem block3220_21_0_28 : part kit data 2 2 0 [9, 192, 258] (win p32_21 0 28) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_21 : [[9, 192, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_21) (n:=28) (by decide +kernel) block3220_21_0_28) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_21Unit : (win reps3 21 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 21 1 = [[9, 192, 258]] by decide +kernel]
  exact head3220_21
theorem block3220_22_0_32 : part kit data 2 2 0 [12, 80, 160] (win p32_22 0 32) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_22 : [[12, 80, 160]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_22) (n:=32) (by decide +kernel) block3220_22_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_22Unit : (win reps3 22 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 22 1 = [[12, 80, 160]] by decide +kernel]
  exact head3220_22
theorem block3220_23_0_29 : part kit data 2 2 0 [12, 80, 257] (win p32_23 0 29) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_23 : [[12, 80, 257]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_23) (n:=29) (by decide +kernel) block3220_23_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_23Unit : (win reps3 23 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 23 1 = [[12, 80, 257]] by decide +kernel]
  exact head3220_23

end EFL13M33Three.QuadNine.OddFour.Tables.Y6
