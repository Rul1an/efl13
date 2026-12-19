module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY0G2
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY0G9
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section
set_option Elab.async false

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_0_0_22 : part kit data 3 1 0 [9, 18, 36] (win p33_0 0 22) 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323391 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_0 : [[9, 18, 36]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_0) (n:=22) (by decide +kernel) block3310_0_0_22) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_0Unit : (win reps3 0 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 0 1 = [[9, 18, 36]] by decide +kernel]
  exact head3310_0
theorem block3310_1_0_27 : part kit data 3 1 0 [9, 18, 68] (win p33_1 0 27) 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323391 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_1 : [[9, 18, 68]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_1) (n:=27) (by decide +kernel) block3310_1_0_27) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_1Unit : (win reps3 1 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 1 1 = [[9, 18, 68]] by decide +kernel]
  exact head3310_1
theorem block3310_2_0_27 : part kit data 3 1 0 [9, 18, 96] (win p33_2 0 27) 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323391 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_2 : [[9, 18, 96]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_2) (n:=27) (by decide +kernel) block3310_2_0_27) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_2Unit : (win reps3 2 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 2 1 = [[9, 18, 96]] by decide +kernel]
  exact head3310_2
theorem block3310_3_0_27 : part kit data 3 1 0 [9, 18, 132] (win p33_3 0 27) 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323391 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_3 : [[9, 18, 132]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_3) (n:=27) (by decide +kernel) block3310_3_0_27) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_3Unit : (win reps3 3 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 3 1 = [[9, 18, 132]] by decide +kernel]
  exact head3310_3
theorem block3310_4_0_26 : part kit data 3 1 0 [9, 48, 66] (win p33_4 0 26) 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323391 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_4 : [[9, 48, 66]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_4) (n:=26) (by decide +kernel) block3310_4_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_4Unit : (win reps3 4 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 4 1 = [[9, 48, 66]] by decide +kernel]
  exact head3310_4
theorem block3310_5_0_31 : part kit data 3 1 0 [9, 48, 258] (win p33_5 0 31) 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323391 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_5 : [[9, 48, 258]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_5) (n:=31) (by decide +kernel) block3310_5_0_31) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_5Unit : (win reps3 5 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 5 1 = [[9, 48, 258]] by decide +kernel]
  exact head3310_5
theorem block3310_6_0_33 : part kit data 3 1 0 [9, 66, 132] (win p33_6 0 33) 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323391 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_6 : [[9, 66, 132]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_6) (n:=33) (by decide +kernel) block3310_6_0_33) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_6Unit : (win reps3 6 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 6 1 = [[9, 66, 132]] by decide +kernel]
  exact head3310_6
theorem block3310_7_0_31 : part kit data 3 1 0 [9, 66, 144] (win p33_7 0 31) 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323391 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_7 : [[9, 66, 144]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_7) (n:=31) (by decide +kernel) block3310_7_0_31) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_7Unit : (win reps3 7 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 7 1 = [[9, 66, 144]] by decide +kernel]
  exact head3310_7

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_8_0_31 : part kit data 3 1 0 [9, 66, 260] (win p33_8 0 31) 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323391 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_8 : [[9, 66, 260]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_8) (n:=31) (by decide +kernel) block3310_8_0_31) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_8Unit : (win reps3 8 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 8 1 = [[9, 66, 260]] by decide +kernel]
  exact head3310_8
theorem block3310_9_0_30 : part kit data 3 1 0 [9, 96, 144] (win p33_9 0 30) 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323391 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_9 : [[9, 96, 144]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_9) (n:=30) (by decide +kernel) block3310_9_0_30) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_9Unit : (win reps3 9 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 9 1 = [[9, 96, 144]] by decide +kernel]
  exact head3310_9
theorem block3310_10_0_33 : part kit data 3 1 0 [9, 96, 258] (win p33_10 0 33) 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323391 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_10 : [[9, 96, 258]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_10) (n:=33) (by decide +kernel) block3310_10_0_33) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_10Unit : (win reps3 10 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 10 1 = [[9, 96, 258]] by decide +kernel]
  exact head3310_10
theorem block3310_11_0_31 : part kit data 3 1 0 [24, 65, 130] (win p33_11 0 31) 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323391 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_11 : [[24, 65, 130]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_11) (n:=31) (by decide +kernel) block3310_11_0_31) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_11Unit : (win reps3 11 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 11 1 = [[24, 65, 130]] by decide +kernel]
  exact head3310_11
theorem block3310_12_0_33 : part kit data 3 1 0 [24, 96, 129] (win p33_12 0 33) 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323391 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_12 : [[24, 96, 129]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_12) (n:=33) (by decide +kernel) block3310_12_0_33) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_12Unit : (win reps3 12 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 12 1 = [[24, 96, 129]] by decide +kernel]
  exact head3310_12
theorem block3310_13_0_33 : part kit data 3 1 0 [24, 129, 258] (win p33_13 0 33) 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323391 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_13 : [[24, 129, 258]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_13) (n:=33) (by decide +kernel) block3310_13_0_33) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_13Unit : (win reps3 13 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 13 1 = [[24, 129, 258]] by decide +kernel]
  exact head3310_13
theorem block3310_14_0_39 : part kit data 3 1 0 [65, 130, 260] (win p33_14 0 39) 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323391 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_14 : [[65, 130, 260]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_14) (n:=39) (by decide +kernel) block3310_14_0_39) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_14Unit : (win reps3 14 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 14 1 = [[65, 130, 260]] by decide +kernel]
  exact head3310_14
theorem block3310_15_0_35 : part kit data 3 1 0 [65, 130, 264] (win p33_15 0 35) 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323391 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_15 : [[65, 130, 264]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_15) (n:=35) (by decide +kernel) block3310_15_0_35) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_15Unit : (win reps3 15 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 15 1 = [[65, 130, 264]] by decide +kernel]
  exact head3310_15

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_16_0_30 : part kit data 3 1 0 [65, 144, 264] (win p33_16 0 30) 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323391 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_16 : [[65, 144, 264]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_16) (n:=30) (by decide +kernel) block3310_16_0_30) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_16Unit : (win reps3 16 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 16 1 = [[65, 144, 264]] by decide +kernel]
  exact head3310_16
theorem block3310_17_0_21 : part kit data 3 1 0 [96, 144, 264] (win p33_17 0 21) 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323391 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_17 : [[96, 144, 264]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_17) (n:=21) (by decide +kernel) block3310_17_0_21) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_17Unit : (win reps3 17 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 17 1 = [[96, 144, 264]] by decide +kernel]
  exact head3310_17

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book3310Join_0_2 : (win reps3 0 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=0) (n:=1) (m:=1) head3310_0Unit head3310_1Unit
theorem book3310Join_2_4 : (win reps3 2 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=2) (n:=1) (m:=1) head3310_2Unit head3310_3Unit
theorem book3310Join_0_4 : (win reps3 0 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=0) (n:=2) (m:=2) book3310Join_0_2 book3310Join_2_4
theorem book3310Join_4_6 : (win reps3 4 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=4) (n:=1) (m:=1) head3310_4Unit head3310_5Unit
theorem book3310Join_7_9 : (win reps3 7 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=7) (n:=1) (m:=1) head3310_7Unit head3310_8Unit
theorem book3310Join_6_9 : (win reps3 6 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=6) (n:=1) (m:=2) head3310_6Unit book3310Join_7_9
theorem book3310Join_4_9 : (win reps3 4 5).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=4) (n:=2) (m:=3) book3310Join_4_6 book3310Join_6_9
theorem book3310Join_0_9 : (win reps3 0 9).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=0) (n:=4) (m:=5) book3310Join_0_4 book3310Join_4_9
theorem book3310Join_9_11 : (win reps3 9 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=9) (n:=1) (m:=1) head3310_9Unit head3310_10Unit
theorem book3310Join_11_13 : (win reps3 11 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=11) (n:=1) (m:=1) head3310_11Unit head3310_12Unit
theorem book3310Join_9_13 : (win reps3 9 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=9) (n:=2) (m:=2) book3310Join_9_11 book3310Join_11_13
theorem book3310Join_13_15 : (win reps3 13 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=13) (n:=1) (m:=1) head3310_13Unit head3310_14Unit
theorem book3310Join_16_18 : (win reps3 16 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=16) (n:=1) (m:=1) head3310_16Unit head3310_17Unit
theorem book3310Join_15_18 : (win reps3 15 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=15) (n:=1) (m:=2) head3310_15Unit book3310Join_16_18
theorem book3310Join_13_18 : (win reps3 13 5).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=13) (n:=2) (m:=3) book3310Join_13_15 book3310Join_15_18
theorem book3310Join_9_18 : (win reps3 9 9).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=9) (n:=4) (m:=5) book3310Join_9_13 book3310Join_13_18
theorem book3310Join_0_18 : (win reps3 0 18).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=0) (n:=9) (m:=9) book3310Join_0_9 book3310Join_9_18
theorem book3310 : (kit.heads 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  endAll (xs:=reps3) (n:=18) (by decide +kernel) book3310Join_0_18

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_0_0_27 : part kit data 2 2 0 [9, 18, 36] (win p32_0 0 27) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_0 : [[9, 18, 36]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_0) (n:=27) (by decide +kernel) block3220_0_0_27) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_0Unit : (win reps3 0 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 0 1 = [[9, 18, 36]] by decide +kernel]
  exact head3220_0
theorem block3220_1_0_36 : part kit data 2 2 0 [9, 18, 68] (win p32_1 0 36) 327357812542117076199171025840824910276018462261247 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_1_36_38 : part kit data 2 2 0 [9, 18, 68] (win p32_1 36 2) 46786651216084509460595918866911234284868548004037 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_1Join_0_38 : part kit data 2 2 0 [9, 18, 68] (win p32_1 0 38) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=36) (m:=2) block3220_1_0_36 block3220_1_36_38 (by decide +kernel)
theorem head3220_1 : [[9, 18, 68]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_1) (n:=38) (by decide +kernel) block3220_1Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_1Unit : (win reps3 1 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 1 1 = [[9, 18, 68]] by decide +kernel]
  exact head3220_1
theorem block3220_2_0_35 : part kit data 2 2 0 [9, 18, 96] (win p32_2 0 35) 187072209575633314594704150879977229656505219809279 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_2_35_36 : part kit data 2 2 0 [9, 18, 96] (win p32_2 35 1) 187095045565939199307109985832672541184249684820103 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_2Join_0_36 : part kit data 2 2 0 [9, 18, 96] (win p32_2 0 36) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=35) (m:=1) block3220_2_0_35 block3220_2_35_36 (by decide +kernel)
theorem head3220_2 : [[9, 18, 96]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_2) (n:=36) (by decide +kernel) block3220_2Join_0_36) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_2Unit : (win reps3 2 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 2 1 = [[9, 18, 96]] by decide +kernel]
  exact head3220_2
theorem block3220_3_0_34 : part kit data 2 2 0 [9, 18, 132] (win p32_3 0 34) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_3 : [[9, 18, 132]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_3) (n:=34) (by decide +kernel) block3220_3_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_3Unit : (win reps3 3 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 3 1 = [[9, 18, 132]] by decide +kernel]
  exact head3220_3
theorem block3220_4_0_36 : part kit data 2 2 0 [9, 48, 66] (win p32_4 0 36) 373779043747378421330592395967188517585876288536575 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_4_36_38 : part kit data 2 2 0 [9, 48, 66] (win p32_4 36 2) 365376280701492227010091719230106073067524626233 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_4Join_0_38 : part kit data 2 2 0 [9, 48, 66] (win p32_4 0 38) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=36) (m:=2) block3220_4_0_36 block3220_4_36_38 (by decide +kernel)
theorem head3220_4 : [[9, 48, 66]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_4) (n:=38) (by decide +kernel) block3220_4Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_4Unit : (win reps3 4 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 4 1 = [[9, 48, 66]] by decide +kernel]
  exact head3220_4
theorem block3220_5_0_36 : part kit data 2 2 0 [9, 48, 258] (win p32_5 0 36) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_5 : [[9, 48, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_5) (n:=36) (by decide +kernel) block3220_5_0_36) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_5Unit : (win reps3 5 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 5 1 = [[9, 48, 258]] by decide +kernel]
  exact head3220_5
theorem block3220_6_0_34 : part kit data 2 2 0 [9, 66, 132] (win p32_6 0 34) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_6 : [[9, 66, 132]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_6) (n:=34) (by decide +kernel) block3220_6_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_6Unit : (win reps3 6 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 6 1 = [[9, 66, 132]] by decide +kernel]
  exact head3220_6
theorem block3220_7_0_35 : part kit data 2 2 0 [9, 66, 144] (win p32_7 0 35) 372454362755654936279162963672092688314466425634815 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_7_35_44 : part kit data 2 2 0 [9, 66, 144] (win p32_7 35 9) 194973650317771253410908327126822783349768862278719 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_7Join_0_44 : part kit data 2 2 0 [9, 66, 144] (win p32_7 0 44) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=35) (m:=9) block3220_7_0_35 block3220_7_35_44 (by decide +kernel)
theorem head3220_7 : [[9, 66, 144]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_7) (n:=44) (by decide +kernel) block3220_7Join_0_44) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_7Unit : (win reps3 7 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 7 1 = [[9, 66, 144]] by decide +kernel]
  exact head3220_7

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_8_0_34 : part kit data 2 2 0 [9, 66, 260] (win p32_8 0 34) 374138710165940323220619084031416868075078361808895 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_8_34_35 : part kit data 2 2 0 [9, 66, 260] (win p32_8 34 1) 93543241724539604018525569776832914635903073308834 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_8Join_0_35 : part kit data 2 2 0 [9, 66, 260] (win p32_8 0 35) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=34) (m:=1) block3220_8_0_34 block3220_8_34_35 (by decide +kernel)
theorem head3220_8 : [[9, 66, 260]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_8) (n:=35) (by decide +kernel) block3220_8Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_8Unit : (win reps3 8 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 8 1 = [[9, 66, 260]] by decide +kernel]
  exact head3220_8
theorem block3220_9_0_35 : part kit data 2 2 0 [9, 96, 144] (win p32_9 0 35) 373779033903429582354510642701972788178078725570559 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_9_35_42 : part kit data 2 2 0 [9, 96, 144] (win p32_9 35 7) 187690217717142518838717428431639512464431344991743 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_9Join_0_42 : part kit data 2 2 0 [9, 96, 144] (win p32_9 0 42) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=35) (m:=7) block3220_9_0_35 block3220_9_35_42 (by decide +kernel)
theorem head3220_9 : [[9, 96, 144]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_9) (n:=42) (by decide +kernel) block3220_9Join_0_42) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_9Unit : (win reps3 9 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 9 1 = [[9, 96, 144]] by decide +kernel]
  exact head3220_9
theorem block3220_10_0_35 : part kit data 2 2 0 [9, 96, 258] (win p32_10 0 35) 350394999422561724027099611813910947233928398766079 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_10_35_42 : part kit data 2 2 0 [9, 96, 258] (win p32_10 35 7) 88107987731310622169115429594313887545710135295375 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_10Join_0_42 : part kit data 2 2 0 [9, 96, 258] (win p32_10 0 42) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=35) (m:=7) block3220_10_0_35 block3220_10_35_42 (by decide +kernel)
theorem head3220_10 : [[9, 96, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_10) (n:=42) (by decide +kernel) block3220_10Join_0_42) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_10Unit : (win reps3 10 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 10 1 = [[9, 96, 258]] by decide +kernel]
  exact head3220_10
theorem block3220_11_0_36 : part kit data 2 2 0 [24, 65, 130] (win p32_11 0 36) 374144419153818746940047689635701539467251997999103 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_11_36_37 : part kit data 2 2 0 [24, 65, 130] (win p32_11 36 1) 280973689802560063288395858336550140720912384655360 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_11Join_0_37 : part kit data 2 2 0 [24, 65, 130] (win p32_11 0 37) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=36) (m:=1) block3220_11_0_36 block3220_11_36_37 (by decide +kernel)
theorem head3220_11 : [[24, 65, 130]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_11) (n:=37) (by decide +kernel) block3220_11Join_0_37) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_11Unit : (win reps3 11 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 11 1 = [[24, 65, 130]] by decide +kernel]
  exact head3220_11
theorem block3220_12_0_35 : part kit data 2 2 0 [24, 96, 129] (win p32_12 0 35) 374144396855965948529520175638469588762839813718015 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_12_35_36 : part kit data 2 2 0 [24, 96, 129] (win p32_12 35 1) 23431326077860530142961972353090196226995468664832 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_12Join_0_36 : part kit data 2 2 0 [24, 96, 129] (win p32_12 0 36) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=35) (m:=1) block3220_12_0_35 block3220_12_35_36 (by decide +kernel)
theorem head3220_12 : [[24, 96, 129]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_12) (n:=36) (by decide +kernel) block3220_12Join_0_36) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_12Unit : (win reps3 12 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 12 1 = [[24, 96, 129]] by decide +kernel]
  exact head3220_12
theorem block3220_13_0_32 : part kit data 2 2 0 [24, 129, 258] (win p32_13 0 32) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_13 : [[24, 129, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_13) (n:=32) (by decide +kernel) block3220_13_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_13Unit : (win reps3 13 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 13 1 = [[24, 129, 258]] by decide +kernel]
  exact head3220_13
theorem block3220_14_0_32 : part kit data 2 2 0 [65, 130, 260] (win p32_14 0 32) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_14 : [[65, 130, 260]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_14) (n:=32) (by decide +kernel) block3220_14_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_14Unit : (win reps3 14 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 14 1 = [[65, 130, 260]] by decide +kernel]
  exact head3220_14
theorem block3220_15_0_35 : part kit data 2 2 0 [65, 130, 264] (win p32_15 0 35) 371037300929684955487096288956385286891772370223103 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_15_35_38 : part kit data 2 2 0 [65, 130, 264] (win p32_15 35 3) 191663665429956011775607054361242765668308196786176 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_15Join_0_38 : part kit data 2 2 0 [65, 130, 264] (win p32_15 0 38) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=35) (m:=3) block3220_15_0_35 block3220_15_35_38 (by decide +kernel)
theorem head3220_15 : [[65, 130, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_15) (n:=38) (by decide +kernel) block3220_15Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_15Unit : (win reps3 15 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 15 1 = [[65, 130, 264]] by decide +kernel]
  exact head3220_15

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_16_0_35 : part kit data 2 2 0 [65, 144, 264] (win p32_16 0 35) 344183635591427637236967778104684651128972113870847 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_16_35_38 : part kit data 2 2 0 [65, 144, 264] (win p32_16 35 3) 217032993174604830689165710158658975643794739240965 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_16Join_0_38 : part kit data 2 2 0 [65, 144, 264] (win p32_16 0 38) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=35) (m:=3) block3220_16_0_35 block3220_16_35_38 (by decide +kernel)
theorem head3220_16 : [[65, 144, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_16) (n:=38) (by decide +kernel) block3220_16Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_16Unit : (win reps3 16 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 16 1 = [[65, 144, 264]] by decide +kernel]
  exact head3220_16
theorem block3220_17_0_32 : part kit data 2 2 0 [96, 144, 264] (win p32_17 0 32) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_17 : [[96, 144, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_17) (n:=32) (by decide +kernel) block3220_17_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_17Unit : (win reps3 17 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 17 1 = [[96, 144, 264]] by decide +kernel]
  exact head3220_17

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book3220Join_0_2 : (win reps3 0 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=0) (n:=1) (m:=1) head3220_0Unit head3220_1Unit
theorem book3220Join_2_4 : (win reps3 2 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=2) (n:=1) (m:=1) head3220_2Unit head3220_3Unit
theorem book3220Join_0_4 : (win reps3 0 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=0) (n:=2) (m:=2) book3220Join_0_2 book3220Join_2_4
theorem book3220Join_4_6 : (win reps3 4 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=4) (n:=1) (m:=1) head3220_4Unit head3220_5Unit
theorem book3220Join_7_9 : (win reps3 7 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=7) (n:=1) (m:=1) head3220_7Unit head3220_8Unit
theorem book3220Join_6_9 : (win reps3 6 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=6) (n:=1) (m:=2) head3220_6Unit book3220Join_7_9
theorem book3220Join_4_9 : (win reps3 4 5).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=4) (n:=2) (m:=3) book3220Join_4_6 book3220Join_6_9
theorem book3220Join_0_9 : (win reps3 0 9).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=0) (n:=4) (m:=5) book3220Join_0_4 book3220Join_4_9
theorem book3220Join_9_11 : (win reps3 9 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=9) (n:=1) (m:=1) head3220_9Unit head3220_10Unit
theorem book3220Join_11_13 : (win reps3 11 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=11) (n:=1) (m:=1) head3220_11Unit head3220_12Unit
theorem book3220Join_9_13 : (win reps3 9 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=9) (n:=2) (m:=2) book3220Join_9_11 book3220Join_11_13
theorem book3220Join_13_15 : (win reps3 13 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=13) (n:=1) (m:=1) head3220_13Unit head3220_14Unit
theorem book3220Join_16_18 : (win reps3 16 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=16) (n:=1) (m:=1) head3220_16Unit head3220_17Unit
theorem book3220Join_15_18 : (win reps3 15 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=15) (n:=1) (m:=2) head3220_15Unit book3220Join_16_18
theorem book3220Join_13_18 : (win reps3 13 5).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=13) (n:=2) (m:=3) book3220Join_13_15 book3220Join_15_18
theorem book3220Join_9_18 : (win reps3 9 9).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=9) (n:=4) (m:=5) book3220Join_9_13 book3220Join_13_18
theorem book3220Join_0_18 : (win reps3 0 18).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=0) (n:=9) (m:=9) book3220Join_0_9 book3220Join_9_18
theorem book3220 : (kit.heads 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  endAll (xs:=reps3) (n:=18) (by decide +kernel) book3220Join_0_18

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_0_0_18 : part kit data 2 1 1 [9, 18, 36] (win p32_0 0 18) 116695290474075867858197855091276799881294508718079 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_0_18_27 : part kit data 2 1 1 [9, 18, 36] (win p32_0 18 9) 260372143568776458189714156016925605385867567296507 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_0Join_0_27 : part kit data 2 1 1 [9, 18, 36] (win p32_0 0 27) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=9) block3211_0_0_18 block3211_0_18_27 (by decide +kernel)
theorem head3211_0 : [[9, 18, 36]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_0) (n:=27) (by decide +kernel) block3211_0Join_0_27) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_0Unit : (win reps3 0 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 0 1 = [[9, 18, 36]] by decide +kernel]
  exact head3211_0
theorem block3211_1_0_18 : part kit data 2 1 1 [9, 18, 68] (win p32_1 0 18) 233295586281242413845142399893780388673213729603583 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_1_18_35 : part kit data 2 1 1 [9, 18, 68] (win p32_1 18 17) 107215052522255371803464229058710484342136057227005 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_1_35_38 : part kit data 2 1 1 [9, 18, 68] (win p32_1 35 3) 46787364839930862440536448009900570789373666756805 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_1Join_18_38 : part kit data 2 1 1 [9, 18, 68] (win p32_1 18 20) 154002417362186192705623332607675297142327529303805 = true :=
  splitPart (i:=18) (n:=17) (m:=3) block3211_1_18_35 block3211_1_35_38 (by decide +kernel)
theorem block3211_1Join_0_38 : part kit data 2 1 1 [9, 18, 68] (win p32_1 0 38) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=20) block3211_1_0_18 block3211_1Join_18_38 (by decide +kernel)
theorem head3211_1 : [[9, 18, 68]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_1) (n:=38) (by decide +kernel) block3211_1Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_1Unit : (win reps3 1 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 1 1 = [[9, 18, 68]] by decide +kernel]
  exact head3211_1
theorem block3211_2_0_17 : part kit data 2 1 1 [9, 18, 96] (win p32_2 0 17) 53796787765214856509395774897941746122683523530171 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_2_17_33 : part kit data 2 1 1 [9, 18, 96] (win p32_2 17 16) 180078486375995042461855061283745758246781725890799 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_2_33_36 : part kit data 2 1 1 [9, 18, 96] (win p32_2 33 3) 187883778420909392532410574461240802801813758679727 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_2Join_17_36 : part kit data 2 1 1 [9, 18, 96] (win p32_2 17 19) 367927297195085467018293912716978656520232050285295 = true :=
  splitPart (i:=17) (n:=16) (m:=3) block3211_2_17_33 block3211_2_33_36 (by decide +kernel)
theorem block3211_2Join_0_36 : part kit data 2 1 1 [9, 18, 96] (win p32_2 0 36) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=19) block3211_2_0_17 block3211_2Join_17_36 (by decide +kernel)
theorem head3211_2 : [[9, 18, 96]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_2) (n:=36) (by decide +kernel) block3211_2Join_0_36) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_2Unit : (win reps3 2 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 2 1 = [[9, 18, 96]] by decide +kernel]
  exact head3211_2
theorem block3211_3_0_17 : part kit data 2 1 1 [9, 18, 132] (win p32_3 0 17) 319419410151344397333123221678676634261937566253055 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_3_17_34 : part kit data 2 1 1 [9, 18, 132] (win p32_3 17 17) 162922519204986159472737907516542532641569867823679 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_3Join_0_34 : part kit data 2 1 1 [9, 18, 132] (win p32_3 0 34) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=17) block3211_3_0_17 block3211_3_17_34 (by decide +kernel)
theorem head3211_3 : [[9, 18, 132]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_3) (n:=34) (by decide +kernel) block3211_3Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_3Unit : (win reps3 3 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 3 1 = [[9, 18, 132]] by decide +kernel]
  exact head3211_3
theorem block3211_4_0_18 : part kit data 2 1 1 [9, 48, 66] (win p32_4 0 18) 372234095507054421497683908787033511398207214583807 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_4_18_34 : part kit data 2 1 1 [9, 48, 66] (win p32_4 18 16) 24289546173001075682674833252815892660325404893691 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_4_34_38 : part kit data 2 1 1 [9, 48, 66] (win p32_4 34 4) 1826900567569678271425916963991360570479923148665 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_4Join_18_38 : part kit data 2 1 1 [9, 48, 66] (win p32_4 18 20) 26116445868859046629292294300304508626437972686843 = true :=
  splitPart (i:=18) (n:=16) (m:=4) block3211_4_18_34 block3211_4_34_38 (by decide +kernel)
theorem block3211_4Join_0_38 : part kit data 2 1 1 [9, 48, 66] (win p32_4 0 38) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=20) block3211_4_0_18 block3211_4Join_18_38 (by decide +kernel)
theorem head3211_4 : [[9, 48, 66]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_4) (n:=38) (by decide +kernel) block3211_4Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_4Unit : (win reps3 4 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 4 1 = [[9, 48, 66]] by decide +kernel]
  exact head3211_4

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_5_0_18 : part kit data 2 1 1 [9, 48, 258] (win p32_5 0 18) 87768400963063862850494538508011407268751263662079 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_5_18_34 : part kit data 2 1 1 [9, 48, 258] (win p32_5 18 16) 98624463889513434710453339063435946464222134317023 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_5_34_36 : part kit data 2 1 1 [9, 48, 258] (win p32_5 34 2) 234571012803775677603907790977180579283510160198172 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_5Join_18_36 : part kit data 2 1 1 [9, 48, 258] (win p32_5 18 18) 333195476692182530007867711696345533357697550757855 = true :=
  splitPart (i:=18) (n:=16) (m:=2) block3211_5_18_34 block3211_5_34_36 (by decide +kernel)
theorem block3211_5Join_0_36 : part kit data 2 1 1 [9, 48, 258] (win p32_5 0 36) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=18) block3211_5_0_18 block3211_5Join_18_36 (by decide +kernel)
theorem head3211_5 : [[9, 48, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_5) (n:=36) (by decide +kernel) block3211_5Join_0_36) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_5Unit : (win reps3 5 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 5 1 = [[9, 48, 258]] by decide +kernel]
  exact head3211_5
theorem block3211_6_0_16 : part kit data 2 1 1 [9, 66, 132] (win p32_6 0 16) 111406185102916536697594297459922479499454507778047 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_6_16_33 : part kit data 2 1 1 [9, 66, 132] (win p32_6 16 17) 280276968806543452106716258317065818706823514680063 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_6_33_34 : part kit data 2 1 1 [9, 66, 132] (win p32_6 33 1) 8814682185862482765541462301975523231584644760112 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_6Join_16_34 : part kit data 2 1 1 [9, 66, 132] (win p32_6 16 18) 280322641081244262333978203205424846696262358788863 = true :=
  splitPart (i:=16) (n:=17) (m:=1) block3211_6_16_33 block3211_6_33_34 (by decide +kernel)
theorem block3211_6Join_0_34 : part kit data 2 1 1 [9, 66, 132] (win p32_6 0 34) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=16) (m:=18) block3211_6_0_16 block3211_6Join_16_34 (by decide +kernel)
theorem head3211_6 : [[9, 66, 132]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_6) (n:=34) (by decide +kernel) block3211_6Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_6Unit : (win reps3 6 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 6 1 = [[9, 66, 132]] by decide +kernel]
  exact head3211_6
theorem block3211_7_0_16 : part kit data 2 1 1 [9, 66, 144] (win p32_7 0 16) 266472632877257929633399668808931654595954884992767 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_7_16_33 : part kit data 2 1 1 [9, 66, 144] (win p32_7 16 17) 295259172154925956685127419492924171283042780281983 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_7_33_44 : part kit data 2 1 1 [9, 66, 144] (win p32_7 33 11) 289331849789690423662235628307870295627262062736703 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_7Join_16_44 : part kit data 2 1 1 [9, 66, 144] (win p32_7 16 28) 303982706596618322677712066478093613743845075844479 = true :=
  splitPart (i:=16) (n:=17) (m:=11) block3211_7_16_33 block3211_7_33_44 (by decide +kernel)
theorem block3211_7Join_0_44 : part kit data 2 1 1 [9, 66, 144] (win p32_7 0 44) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=16) (m:=28) block3211_7_0_16 block3211_7Join_16_44 (by decide +kernel)
theorem head3211_7 : [[9, 66, 144]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_7) (n:=44) (by decide +kernel) block3211_7Join_0_44) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_7Unit : (win reps3 7 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 7 1 = [[9, 66, 144]] by decide +kernel]
  exact head3211_7
theorem block3211_8_0_17 : part kit data 2 1 1 [9, 66, 260] (win p32_8 0 17) 334629429042414653576267112366818731321604708499327 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_8_17_33 : part kit data 2 1 1 [9, 66, 260] (win p32_8 17 16) 180632813345167598637040511451526166347067798296063 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_8_33_35 : part kit data 2 1 1 [9, 66, 260] (win p32_8 33 2) 93546096219925015938288924288811099006450754703522 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_8Join_17_35 : part kit data 2 1 1 [9, 66, 260] (win p32_8 17 18) 180642804079016540356207919453386099789317315745279 = true :=
  splitPart (i:=17) (n:=16) (m:=2) block3211_8_17_33 block3211_8_33_35 (by decide +kernel)
theorem block3211_8Join_0_35 : part kit data 2 1 1 [9, 66, 260] (win p32_8 0 35) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=18) block3211_8_0_17 block3211_8Join_17_35 (by decide +kernel)
theorem head3211_8 : [[9, 66, 260]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_8) (n:=35) (by decide +kernel) block3211_8Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_8Unit : (win reps3 8 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 8 1 = [[9, 66, 260]] by decide +kernel]
  exact head3211_8
theorem block3211_9_0_17 : part kit data 2 1 1 [9, 96, 144] (win p32_9 0 17) 266815304044180414394733620144696851550181959630847 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_9_17_33 : part kit data 2 1 1 [9, 96, 144] (win p32_9 17 16) 300642825115055565210098709677719457176999969815759 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_9_33_42 : part kit data 2 1 1 [9, 96, 144] (win p32_9 33 9) 187691009393663528075628198743283670064654976761343 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_9Join_17_42 : part kit data 2 1 1 [9, 96, 144] (win p32_9 17 25) 301054618262717876878630414954832263363469187481087 = true :=
  splitPart (i:=17) (n:=16) (m:=9) block3211_9_17_33 block3211_9_33_42 (by decide +kernel)
theorem block3211_9Join_0_42 : part kit data 2 1 1 [9, 96, 144] (win p32_9 0 42) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=25) block3211_9_0_17 block3211_9Join_17_42 (by decide +kernel)
theorem head3211_9 : [[9, 96, 144]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_9) (n:=42) (by decide +kernel) block3211_9Join_0_42) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_9Unit : (win reps3 9 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 9 1 = [[9, 96, 144]] by decide +kernel]
  exact head3211_9

end EFL13M33Three.QuadNine.OddFour.Tables.Y0
