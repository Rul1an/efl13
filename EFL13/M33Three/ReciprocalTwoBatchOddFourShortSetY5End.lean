module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY5G11
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY5G20
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY5End
@[expose] public section
set_option Elab.async false

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_40_0_34 : part kit data 2 2 0 [10, 68, 257] (win p32_40 0 34) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_40 : [[10, 68, 257]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_40) (n:=34) (by decide +kernel) block3220_40_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_40Unit : (win reps3 40 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 40 1 = [[10, 68, 257]] by decide +kernel]
  exact head3220_40
theorem block3220_41_0_34 : part kit data 2 2 0 [10, 68, 288] (win p32_41 0 34) 21897522609780251774510641181525853806004138868735 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_41_34_41 : part kit data 2 2 0 [10, 68, 288] (win p32_41 34 7) 1537896264663384757940637492057804213862073961836 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_41Join_0_41 : part kit data 2 2 0 [10, 68, 288] (win p32_41 0 41) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=34) (m:=7) block3220_41_0_34 block3220_41_34_41 (by decide +kernel)
theorem head3220_41 : [[10, 68, 288]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_41) (n:=41) (by decide +kernel) block3220_41Join_0_41) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_41Unit : (win reps3 41 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 41 1 = [[10, 68, 288]] by decide +kernel]
  exact head3220_41
theorem block3220_42_0_34 : part kit data 2 2 0 [10, 192, 257] (win p32_42 0 34) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_42 : [[10, 192, 257]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_42) (n:=34) (by decide +kernel) block3220_42_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_42Unit : (win reps3 42 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 42 1 = [[10, 192, 257]] by decide +kernel]
  exact head3220_42
theorem block3220_43_0_34 : part kit data 2 2 0 [10, 192, 288] (win p32_43 0 34) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_43 : [[10, 192, 288]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_43) (n:=34) (by decide +kernel) block3220_43_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_43Unit : (win reps3 43 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 43 1 = [[10, 192, 288]] by decide +kernel]
  exact head3220_43
theorem block3220_44_0_34 : part kit data 2 2 0 [33, 68, 130] (win p32_44 0 34) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_44 : [[33, 68, 130]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_44) (n:=34) (by decide +kernel) block3220_44_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_44Unit : (win reps3 44 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 44 1 = [[33, 68, 130]] by decide +kernel]
  exact head3220_44
theorem block3220_45_0_36 : part kit data 2 2 0 [33, 68, 144] (win p32_45 0 36) 23383981508691763698252427605400083515239246594047 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_45_36_38 : part kit data 2 2 0 [33, 68, 144] (win p32_45 36 2) 730890993222771670252392300218297668851008152712 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_45Join_0_38 : part kit data 2 2 0 [33, 68, 144] (win p32_45 0 38) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=36) (m:=2) block3220_45_0_36 block3220_45_36_38 (by decide +kernel)
theorem head3220_45 : [[33, 68, 144]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_45) (n:=38) (by decide +kernel) block3220_45Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_45Unit : (win reps3 45 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 45 1 = [[33, 68, 144]] by decide +kernel]
  exact head3220_45
theorem block3220_46_0_35 : part kit data 2 2 0 [33, 68, 258] (win p32_46 0 35) 23315518308044560616968159596926952547948548849663 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_46_35_37 : part kit data 2 2 0 [33, 68, 258] (win p32_46 35 2) 251209531882003381778373615733594905729862533158 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_46Join_0_37 : part kit data 2 2 0 [33, 68, 258] (win p32_46 0 37) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=35) (m:=2) block3220_46_0_35 block3220_46_35_37 (by decide +kernel)
theorem head3220_46 : [[33, 68, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_46) (n:=37) (by decide +kernel) block3220_46Join_0_37) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_46Unit : (win reps3 46 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 46 1 = [[33, 68, 258]] by decide +kernel]
  exact head3220_46
theorem block3220_47_0_33 : part kit data 2 2 0 [33, 68, 264] (win p32_47 0 33) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_47 : [[33, 68, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_47) (n:=33) (by decide +kernel) block3220_47_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_47Unit : (win reps3 47 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 47 1 = [[33, 68, 264]] by decide +kernel]
  exact head3220_47

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_48_0_34 : part kit data 2 2 0 [33, 72, 130] (win p32_48 0 34) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_48 : [[33, 72, 130]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_48) (n:=34) (by decide +kernel) block3220_48_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_48Unit : (win reps3 48 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 48 1 = [[33, 72, 130]] by decide +kernel]
  exact head3220_48
theorem block3220_49_0_35 : part kit data 2 2 0 [33, 72, 258] (win p32_49 0 35) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_49 : [[33, 72, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_49) (n:=35) (by decide +kernel) block3220_49_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_49Unit : (win reps3 49 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 49 1 = [[33, 72, 258]] by decide +kernel]
  exact head3220_49
theorem block3220_50_0_34 : part kit data 2 2 0 [33, 192, 258] (win p32_50 0 34) 22972904990576660107753174283878909339814076612079 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_50_34_40 : part kit data 2 2 0 [33, 192, 258] (win p32_50 34 6) 10641989514410892146386073330845106240624163350354 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_50Join_0_40 : part kit data 2 2 0 [33, 192, 258] (win p32_50 0 40) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=34) (m:=6) block3220_50_0_34 block3220_50_34_40 (by decide +kernel)
theorem head3220_50 : [[33, 192, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_50) (n:=40) (by decide +kernel) block3220_50Join_0_40) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_50Unit : (win reps3 50 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 50 1 = [[33, 192, 258]] by decide +kernel]
  exact head3220_50
theorem block3220_51_0_28 : part kit data 2 2 0 [36, 72, 130] (win p32_51 0 28) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_51 : [[36, 72, 130]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_51) (n:=28) (by decide +kernel) block3220_51_0_28) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_51Unit : (win reps3 51 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 51 1 = [[36, 72, 130]] by decide +kernel]
  exact head3220_51
theorem block3220_52_0_34 : part kit data 2 2 0 [36, 72, 144] (win p32_52 0 34) 20452442577526818363322352908088575496020610252799 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_52_34_40 : part kit data 2 2 0 [36, 72, 144] (win p32_52 34 6) 3023730304382413116773293203422857318838265107178 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_52Join_0_40 : part kit data 2 2 0 [36, 72, 144] (win p32_52 0 40) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=34) (m:=6) block3220_52_0_34 block3220_52_34_40 (by decide +kernel)
theorem head3220_52 : [[36, 72, 144]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_52) (n:=40) (by decide +kernel) block3220_52Join_0_40) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_52Unit : (win reps3 52 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 52 1 = [[36, 72, 144]] by decide +kernel]
  exact head3220_52
theorem block3220_53_0_33 : part kit data 2 2 0 [36, 192, 258] (win p32_53 0 33) 11188908286968372487516816358390545723617420771327 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_53_33_36 : part kit data 2 2 0 [36, 192, 258] (win p32_53 33 3) 15119548432685238341120898280737586453426842641155 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_53Join_0_36 : part kit data 2 2 0 [36, 192, 258] (win p32_53 0 36) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=33) (m:=3) block3220_53_0_33 block3220_53_33_36 (by decide +kernel)
theorem head3220_53 : [[36, 192, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_53) (n:=36) (by decide +kernel) block3220_53Join_0_36) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_53Unit : (win reps3 53 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 53 1 = [[36, 192, 258]] by decide +kernel]
  exact head3220_53
theorem block3220_54_0_34 : part kit data 2 2 0 [36, 192, 264] (win p32_54 0 34) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_54 : [[36, 192, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_54) (n:=34) (by decide +kernel) block3220_54_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_54Unit : (win reps3 54 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 54 1 = [[36, 192, 264]] by decide +kernel]
  exact head3220_54

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book3220Join_1_3 : (win reps3 1 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head3220_1Unit head3220_2Unit
theorem book3220Join_0_3 : (win reps3 0 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head3220_0Unit book3220Join_1_3
theorem book3220Join_4_6 : (win reps3 4 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=4) (n:=1) (m:=1) head3220_4Unit head3220_5Unit
theorem book3220Join_3_6 : (win reps3 3 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=3) (n:=1) (m:=2) head3220_3Unit book3220Join_4_6
theorem book3220Join_0_6 : (win reps3 0 6).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=0) (n:=3) (m:=3) book3220Join_0_3 book3220Join_3_6
theorem book3220Join_7_9 : (win reps3 7 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=7) (n:=1) (m:=1) head3220_7Unit head3220_8Unit
theorem book3220Join_6_9 : (win reps3 6 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=6) (n:=1) (m:=2) head3220_6Unit book3220Join_7_9
theorem book3220Join_9_11 : (win reps3 9 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=9) (n:=1) (m:=1) head3220_9Unit head3220_10Unit
theorem book3220Join_11_13 : (win reps3 11 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=11) (n:=1) (m:=1) head3220_11Unit head3220_12Unit
theorem book3220Join_9_13 : (win reps3 9 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=9) (n:=2) (m:=2) book3220Join_9_11 book3220Join_11_13
theorem book3220Join_6_13 : (win reps3 6 7).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=6) (n:=3) (m:=4) book3220Join_6_9 book3220Join_9_13
theorem book3220Join_0_13 : (win reps3 0 13).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=0) (n:=6) (m:=7) book3220Join_0_6 book3220Join_6_13
theorem book3220Join_14_16 : (win reps3 14 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=14) (n:=1) (m:=1) head3220_14Unit head3220_15Unit
theorem book3220Join_13_16 : (win reps3 13 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=13) (n:=1) (m:=2) head3220_13Unit book3220Join_14_16
theorem book3220Join_16_18 : (win reps3 16 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=16) (n:=1) (m:=1) head3220_16Unit head3220_17Unit
theorem book3220Join_18_20 : (win reps3 18 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=18) (n:=1) (m:=1) head3220_18Unit head3220_19Unit
theorem book3220Join_16_20 : (win reps3 16 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=16) (n:=2) (m:=2) book3220Join_16_18 book3220Join_18_20
theorem book3220Join_13_20 : (win reps3 13 7).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=13) (n:=3) (m:=4) book3220Join_13_16 book3220Join_16_20
theorem book3220Join_21_23 : (win reps3 21 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=21) (n:=1) (m:=1) head3220_21Unit head3220_22Unit
theorem book3220Join_20_23 : (win reps3 20 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=20) (n:=1) (m:=2) head3220_20Unit book3220Join_21_23
theorem book3220Join_23_25 : (win reps3 23 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=23) (n:=1) (m:=1) head3220_23Unit head3220_24Unit
theorem book3220Join_25_27 : (win reps3 25 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=25) (n:=1) (m:=1) head3220_25Unit head3220_26Unit
theorem book3220Join_23_27 : (win reps3 23 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=23) (n:=2) (m:=2) book3220Join_23_25 book3220Join_25_27
theorem book3220Join_20_27 : (win reps3 20 7).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=20) (n:=3) (m:=4) book3220Join_20_23 book3220Join_23_27
theorem book3220Join_13_27 : (win reps3 13 14).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=13) (n:=7) (m:=7) book3220Join_13_20 book3220Join_20_27
theorem book3220Join_0_27 : (win reps3 0 27).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=0) (n:=13) (m:=14) book3220Join_0_13 book3220Join_13_27
theorem book3220Join_28_30 : (win reps3 28 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=28) (n:=1) (m:=1) head3220_28Unit head3220_29Unit
theorem book3220Join_27_30 : (win reps3 27 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=27) (n:=1) (m:=2) head3220_27Unit book3220Join_28_30
theorem book3220Join_30_32 : (win reps3 30 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=30) (n:=1) (m:=1) head3220_30Unit head3220_31Unit
theorem book3220Join_32_34 : (win reps3 32 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=32) (n:=1) (m:=1) head3220_32Unit head3220_33Unit
theorem book3220Join_30_34 : (win reps3 30 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=30) (n:=2) (m:=2) book3220Join_30_32 book3220Join_32_34
theorem book3220Join_27_34 : (win reps3 27 7).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=27) (n:=3) (m:=4) book3220Join_27_30 book3220Join_30_34
theorem book3220Join_35_37 : (win reps3 35 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=35) (n:=1) (m:=1) head3220_35Unit head3220_36Unit
theorem book3220Join_34_37 : (win reps3 34 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=34) (n:=1) (m:=2) head3220_34Unit book3220Join_35_37
theorem book3220Join_37_39 : (win reps3 37 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=37) (n:=1) (m:=1) head3220_37Unit head3220_38Unit
theorem book3220Join_39_41 : (win reps3 39 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=39) (n:=1) (m:=1) head3220_39Unit head3220_40Unit
theorem book3220Join_37_41 : (win reps3 37 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=37) (n:=2) (m:=2) book3220Join_37_39 book3220Join_39_41
theorem book3220Join_34_41 : (win reps3 34 7).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=34) (n:=3) (m:=4) book3220Join_34_37 book3220Join_37_41
theorem book3220Join_27_41 : (win reps3 27 14).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=27) (n:=7) (m:=7) book3220Join_27_34 book3220Join_34_41
theorem book3220Join_42_44 : (win reps3 42 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=42) (n:=1) (m:=1) head3220_42Unit head3220_43Unit
theorem book3220Join_41_44 : (win reps3 41 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=41) (n:=1) (m:=2) head3220_41Unit book3220Join_42_44
theorem book3220Join_44_46 : (win reps3 44 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=44) (n:=1) (m:=1) head3220_44Unit head3220_45Unit
theorem book3220Join_46_48 : (win reps3 46 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=46) (n:=1) (m:=1) head3220_46Unit head3220_47Unit
theorem book3220Join_44_48 : (win reps3 44 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=44) (n:=2) (m:=2) book3220Join_44_46 book3220Join_46_48
theorem book3220Join_41_48 : (win reps3 41 7).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=41) (n:=3) (m:=4) book3220Join_41_44 book3220Join_44_48
theorem book3220Join_49_51 : (win reps3 49 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=49) (n:=1) (m:=1) head3220_49Unit head3220_50Unit
theorem book3220Join_48_51 : (win reps3 48 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=48) (n:=1) (m:=2) head3220_48Unit book3220Join_49_51
theorem book3220Join_51_53 : (win reps3 51 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=51) (n:=1) (m:=1) head3220_51Unit head3220_52Unit
theorem book3220Join_53_55 : (win reps3 53 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=53) (n:=1) (m:=1) head3220_53Unit head3220_54Unit
theorem book3220Join_51_55 : (win reps3 51 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=51) (n:=2) (m:=2) book3220Join_51_53 book3220Join_53_55
theorem book3220Join_48_55 : (win reps3 48 7).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=48) (n:=3) (m:=4) book3220Join_48_51 book3220Join_51_55
theorem book3220Join_41_55 : (win reps3 41 14).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=41) (n:=7) (m:=7) book3220Join_41_48 book3220Join_48_55
theorem book3220Join_27_55 : (win reps3 27 28).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=27) (n:=14) (m:=14) book3220Join_27_41 book3220Join_41_55
theorem book3220Join_0_55 : (win reps3 0 55).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=0) (n:=27) (m:=28) book3220Join_0_27 book3220Join_27_55
theorem book3220 : (kit.heads 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  endAll (xs:=reps3) (n:=55) (by decide +kernel) book3220Join_0_55

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_0_0_16 : part kit data 2 1 1 [3, 12, 48] (win p32_0 0 16) 3786831833878016938981395493581040334182846557951 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_0_16_32 : part kit data 2 1 1 [3, 12, 48] (win p32_0 16 16) 7552918694495823791347645695396480058031074049915 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_0_32_35 : part kit data 2 1 1 [3, 12, 48] (win p32_0 32 3) 13521744687655563504316802632621477958231695559449 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_0Join_16_35 : part kit data 2 1 1 [3, 12, 48] (win p32_0 16 19) 19610307248754175416813248254034480683453239918459 = true :=
  splitPart (i:=16) (n:=16) (m:=3) block3211_0_16_32 block3211_0_32_35 (by decide +kernel)
theorem block3211_0Join_0_35 : part kit data 2 1 1 [3, 12, 48] (win p32_0 0 35) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=16) (m:=19) block3211_0_0_16 block3211_0Join_16_35 (by decide +kernel)
theorem head3211_0 : [[3, 12, 48]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_0) (n:=35) (by decide +kernel) block3211_0Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_0Unit : (win reps3 0 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 0 1 = [[3, 12, 48]] by decide +kernel]
  exact head3211_0
theorem block3211_1_0_18 : part kit data 2 1 1 [3, 12, 144] (win p32_1 0 18) 22625784131194423655965346880049640191297129971703 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_1_18_29 : part kit data 2 1 1 [3, 12, 144] (win p32_1 18 11) 12815901155903606180473200960702534444803140861947 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_1Join_0_29 : part kit data 2 1 1 [3, 12, 144] (win p32_1 0 29) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=18) (m:=11) block3211_1_0_18 block3211_1_18_29 (by decide +kernel)
theorem head3211_1 : [[3, 12, 144]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_1) (n:=29) (by decide +kernel) block3211_1Join_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_1Unit : (win reps3 1 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 1 1 = [[3, 12, 144]] by decide +kernel]
  exact head3211_1
theorem block3211_2_0_17 : part kit data 2 1 1 [3, 12, 192] (win p32_2 0 17) 22012463024107871301762932125305310674481955159999 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_2_17_34 : part kit data 2 1 1 [3, 12, 192] (win p32_2 17 17) 11632006592556289838410788983961968622123490409983 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_2_34_35 : part kit data 2 1 1 [3, 12, 192] (win p32_2 34 1) 44601501031858768890851906157239458561262339 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_2Join_17_35 : part kit data 2 1 1 [3, 12, 192] (win p32_2 17 18) 11632051194057321372660497535977153061603157934079 = true :=
  splitPart (i:=17) (n:=17) (m:=1) block3211_2_17_34 block3211_2_34_35 (by decide +kernel)
theorem block3211_2Join_0_35 : part kit data 2 1 1 [3, 12, 192] (win p32_2 0 35) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=18) block3211_2_0_17 block3211_2Join_17_35 (by decide +kernel)
theorem head3211_2 : [[3, 12, 192]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_2) (n:=35) (by decide +kernel) block3211_2Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_2Unit : (win reps3 2 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 2 1 = [[3, 12, 192]] by decide +kernel]
  exact head3211_2
theorem block3211_3_0_17 : part kit data 2 1 1 [3, 12, 288] (win p32_3 0 17) 7304380479926447842103506604590869520358879903743 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_3_17_33 : part kit data 2 1 1 [3, 12, 288] (win p32_3 17 16) 17240745819844322958886572942041072931088719871991 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_3Join_0_33 : part kit data 2 1 1 [3, 12, 288] (win p32_3 0 33) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=16) block3211_3_0_17 block3211_3_17_33 (by decide +kernel)
theorem head3211_3 : [[3, 12, 288]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_3) (n:=33) (by decide +kernel) block3211_3Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_3Unit : (win reps3 3 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 3 1 = [[3, 12, 288]] by decide +kernel]
  exact head3211_3
theorem block3211_4_0_18 : part kit data 2 1 1 [3, 24, 36] (win p32_4 0 18) 14950629693323310206932364318516527328974226650879 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_4_18_31 : part kit data 2 1 1 [3, 24, 36] (win p32_4 18 13) 11634718994274883967495496260777097726897439358975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_4Join_0_31 : part kit data 2 1 1 [3, 24, 36] (win p32_4 0 31) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=18) (m:=13) block3211_4_0_18 block3211_4_18_31 (by decide +kernel)
theorem head3211_4 : [[3, 24, 36]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_4) (n:=31) (by decide +kernel) block3211_4Join_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_4Unit : (win reps3 4 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 4 1 = [[3, 24, 36]] by decide +kernel]
  exact head3211_4

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_5_0_18 : part kit data 2 1 1 [3, 24, 192] (win p32_5 0 18) 11459629748577947412562304038421935718742773661647 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_5_18_33 : part kit data 2 1 1 [3, 24, 192] (win p32_5 18 15) 22156537406340121547777752312970022260231980810238 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_5Join_0_33 : part kit data 2 1 1 [3, 24, 192] (win p32_5 0 33) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=18) (m:=15) block3211_5_0_18 block3211_5_18_33 (by decide +kernel)
theorem head3211_5 : [[3, 24, 192]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_5) (n:=33) (by decide +kernel) block3211_5Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_5Unit : (win reps3 5 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 5 1 = [[3, 24, 192]] by decide +kernel]
  exact head3211_5
theorem block3211_6_0_17 : part kit data 2 1 1 [3, 36, 72] (win p32_6 0 17) 2202233733286480689524023273444271517578868813823 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_6_17_33 : part kit data 2 1 1 [3, 36, 72] (win p32_6 17 16) 22646841319113508043759783842613954078200056052703 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_6Join_0_33 : part kit data 2 1 1 [3, 36, 72] (win p32_6 0 33) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=16) block3211_6_0_17 block3211_6_17_33 (by decide +kernel)
theorem head3211_6 : [[3, 36, 72]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_6) (n:=33) (by decide +kernel) block3211_6Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_6Unit : (win reps3 6 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 6 1 = [[3, 36, 72]] by decide +kernel]
  exact head3211_6
theorem block3211_7_0_17 : part kit data 2 1 1 [3, 36, 144] (win p32_7 0 17) 7197897209184667951764903616313797181092476747775 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_7_17_31 : part kit data 2 1 1 [3, 36, 144] (win p32_7 17 14) 16735894101953136396302777686158556212488729181423 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_7Join_0_31 : part kit data 2 1 1 [3, 36, 144] (win p32_7 0 31) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=14) block3211_7_0_17 block3211_7_17_31 (by decide +kernel)
theorem head3211_7 : [[3, 36, 144]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_7) (n:=31) (by decide +kernel) block3211_7Join_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_7Unit : (win reps3 7 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 7 1 = [[3, 36, 144]] by decide +kernel]
  exact head3211_7
theorem block3211_8_0_16 : part kit data 2 1 1 [3, 36, 192] (win p32_8 0 16) 16808319922542049812927406816049872635034564818911 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_8_16_31 : part kit data 2 1 1 [3, 36, 192] (win p32_8 16 15) 10960211285224379646437927186534842058176508309374 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_8Join_0_31 : part kit data 2 1 1 [3, 36, 192] (win p32_8 0 31) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=16) (m:=15) block3211_8_0_16 block3211_8_16_31 (by decide +kernel)
theorem head3211_8 : [[3, 36, 192]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_8) (n:=31) (by decide +kernel) block3211_8Join_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_8Unit : (win reps3 8 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 8 1 = [[3, 36, 192]] by decide +kernel]
  exact head3211_8
theorem block3211_9_0_18 : part kit data 2 1 1 [3, 36, 264] (win p32_9 0 18) 13838158757076146829010186629120102618448797368319 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_9_18_32 : part kit data 2 1 1 [3, 36, 264] (win p32_9 18 14) 9938368907867183388705970058930754817238118608703 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_9Join_0_32 : part kit data 2 1 1 [3, 36, 264] (win p32_9 0 32) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=18) (m:=14) block3211_9_0_18 block3211_9_18_32 (by decide +kernel)
theorem head3211_9 : [[3, 36, 264]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_9) (n:=32) (by decide +kernel) block3211_9Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_9Unit : (win reps3 9 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 9 1 = [[3, 36, 264]] by decide +kernel]
  exact head3211_9

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_10_0_17 : part kit data 2 1 1 [3, 48, 72] (win p32_10 0 17) 23034246646133553912459881138787132997619532423167 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_10_17_33 : part kit data 2 1 1 [3, 48, 72] (win p32_10 17 16) 4495007967755730244895256882556265468464297082879 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_10_33_38 : part kit data 2 1 1 [3, 48, 72] (win p32_10 33 5) 257384922661138773999906176210507682895153042546 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_10Join_17_38 : part kit data 2 1 1 [3, 48, 72] (win p32_10 17 21) 4746304786148231889407732671412351417435512897535 = true :=
  splitPart (i:=17) (n:=16) (m:=5) block3211_10_17_33 block3211_10_33_38 (by decide +kernel)
theorem block3211_10Join_0_38 : part kit data 2 1 1 [3, 48, 72] (win p32_10 0 38) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=21) block3211_10_0_17 block3211_10Join_17_38 (by decide +kernel)
theorem head3211_10 : [[3, 48, 72]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_10) (n:=38) (by decide +kernel) block3211_10Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_10Unit : (win reps3 10 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 10 1 = [[3, 48, 72]] by decide +kernel]
  exact head3211_10
theorem block3211_11_0_16 : part kit data 2 1 1 [3, 48, 192] (win p32_11 0 16) 11341492560565435383366617438839519443493928697343 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_11_16_32 : part kit data 2 1 1 [3, 48, 192] (win p32_11 16 16) 10449251369440996830160486307997754214359971621887 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_11_32_38 : part kit data 2 1 1 [3, 48, 192] (win p32_11 32 6) 11835746980466229485052500130358478411562069800279 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_11Join_16_38 : part kit data 2 1 1 [3, 48, 192] (win p32_11 16 22) 22284998346164120268940210886735481365799381204991 = true :=
  splitPart (i:=16) (n:=16) (m:=6) block3211_11_16_32 block3211_11_32_38 (by decide +kernel)
theorem block3211_11Join_0_38 : part kit data 2 1 1 [3, 48, 192] (win p32_11 0 38) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=16) (m:=22) block3211_11_0_16 block3211_11Join_16_38 (by decide +kernel)
theorem head3211_11 : [[3, 48, 192]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_11) (n:=38) (by decide +kernel) block3211_11Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_11Unit : (win reps3 11 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 11 1 = [[3, 48, 192]] by decide +kernel]
  exact head3211_11
theorem block3211_12_0_17 : part kit data 2 1 1 [3, 48, 264] (win p32_12 0 17) 8766864040105175913895030110997767829319699136511 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_12_17_31 : part kit data 2 1 1 [3, 48, 264] (win p32_12 17 14) 21111145304433253428825704337613009538720811478015 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_12Join_0_31 : part kit data 2 1 1 [3, 48, 264] (win p32_12 0 31) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=14) block3211_12_0_17 block3211_12_17_31 (by decide +kernel)
theorem head3211_12 : [[3, 48, 264]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_12) (n:=31) (by decide +kernel) block3211_12Join_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_12Unit : (win reps3 12 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 12 1 = [[3, 48, 264]] by decide +kernel]
  exact head3211_12
theorem block3211_13_0_17 : part kit data 2 1 1 [3, 144, 264] (win p32_13 0 17) 5787879301131092049924291812402878749017527140335 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_13_17_33 : part kit data 2 1 1 [3, 144, 264] (win p32_13 17 16) 20269388141015079489796187591026978996009276796927 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_13Join_0_33 : part kit data 2 1 1 [3, 144, 264] (win p32_13 0 33) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=16) block3211_13_0_17 block3211_13_17_33 (by decide +kernel)
theorem head3211_13 : [[3, 144, 264]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_13) (n:=33) (by decide +kernel) block3211_13Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_13Unit : (win reps3 13 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 13 1 = [[3, 144, 264]] by decide +kernel]
  exact head3211_13
theorem block3211_14_0_16 : part kit data 2 1 1 [3, 144, 288] (win p32_14 0 16) 1274870333113004019379293349020517489505848000511 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_14_16_32 : part kit data 2 1 1 [3, 144, 288] (win p32_14 16 16) 11514789032143032056575220751027851184741797031919 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_14_32_35 : part kit data 2 1 1 [3, 144, 288] (win p32_14 32 3) 12468759988295767335232886305419988533305667978441 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_14Join_16_35 : part kit data 2 1 1 [3, 144, 288] (win p32_14 16 19) 23252697064409379860985691981091390348436249767919 = true :=
  splitPart (i:=16) (n:=16) (m:=3) block3211_14_16_32 block3211_14_32_35 (by decide +kernel)
theorem block3211_14Join_0_35 : part kit data 2 1 1 [3, 144, 288] (win p32_14 0 35) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=16) (m:=19) block3211_14_0_16 block3211_14Join_16_35 (by decide +kernel)
theorem head3211_14 : [[3, 144, 288]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_14) (n:=35) (by decide +kernel) block3211_14Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_14Unit : (win reps3 14 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 14 1 = [[3, 144, 288]] by decide +kernel]
  exact head3211_14

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_15_0_16 : part kit data 2 1 1 [3, 192, 288] (win p32_15 0 16) 21656008670495714925090277812217423992173730086911 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_15_16_31 : part kit data 2 1 1 [3, 192, 288] (win p32_15 16 15) 20725396677426530313720993236086347968367700066223 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_15_31_37 : part kit data 2 1 1 [3, 192, 288] (win p32_15 31 6) 13157109424474471372348203999792888083486754600750 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_15Join_16_37 : part kit data 2 1 1 [3, 192, 288] (win p32_15 16 21) 22190490128537708768305916578507787336787904298927 = true :=
  splitPart (i:=16) (n:=15) (m:=6) block3211_15_16_31 block3211_15_31_37 (by decide +kernel)
theorem block3211_15Join_0_37 : part kit data 2 1 1 [3, 192, 288] (win p32_15 0 37) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=16) (m:=21) block3211_15_0_16 block3211_15Join_16_37 (by decide +kernel)
theorem head3211_15 : [[3, 192, 288]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_15) (n:=37) (by decide +kernel) block3211_15Join_0_37) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_15Unit : (win reps3 15 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 15 1 = [[3, 192, 288]] by decide +kernel]
  exact head3211_15
theorem block3211_16_0_18 : part kit data 2 1 1 [6, 24, 33] (win p32_16 0 18) 9087361759639210587750687272664184136164636736759 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_16_18_34 : part kit data 2 1 1 [6, 24, 33] (win p32_16 18 16) 14315291548275530553626656857179102212557467217807 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_16Join_0_34 : part kit data 2 1 1 [6, 24, 33] (win p32_16 0 34) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=18) (m:=16) block3211_16_0_18 block3211_16_18_34 (by decide +kernel)
theorem head3211_16 : [[6, 24, 33]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_16) (n:=34) (by decide +kernel) block3211_16Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_16Unit : (win reps3 16 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 16 1 = [[6, 24, 33]] by decide +kernel]
  exact head3211_16
theorem block3211_17_0_16 : part kit data 2 1 1 [6, 24, 192] (win p32_17 0 16) 11048938156510100099476697602497896255431618019295 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_17_16_32 : part kit data 2 1 1 [6, 24, 192] (win p32_17 16 16) 22584220674456692507685740056147329617313357365164 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_17Join_0_32 : part kit data 2 1 1 [6, 24, 192] (win p32_17 0 32) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=16) (m:=16) block3211_17_0_16 block3211_17_16_32 (by decide +kernel)
theorem head3211_17 : [[6, 24, 192]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_17) (n:=32) (by decide +kernel) block3211_17Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_17Unit : (win reps3 17 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 17 1 = [[6, 24, 192]] by decide +kernel]
  exact head3211_17
theorem block3211_18_0_17 : part kit data 2 1 1 [6, 33, 72] (win p32_18 0 17) 19843002735161526413349573100282247326170567671247 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_18_17_33 : part kit data 2 1 1 [6, 33, 72] (win p32_18 17 16) 9401971513467685110622847237489674890086709178359 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_18Join_0_33 : part kit data 2 1 1 [6, 33, 72] (win p32_18 0 33) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=16) block3211_18_0_17 block3211_18_17_33 (by decide +kernel)
theorem head3211_18 : [[6, 33, 72]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_18) (n:=33) (by decide +kernel) block3211_18Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_18Unit : (win reps3 18 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 18 1 = [[6, 33, 72]] by decide +kernel]
  exact head3211_18
theorem block3211_19_0_18 : part kit data 2 1 1 [6, 33, 144] (win p32_19 0 18) 17468905020383946772991408975077899330486433480703 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_19_18_35 : part kit data 2 1 1 [6, 33, 144] (win p32_19 18 17) 7296786200883837897578363902116849260158137759999 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_19_35_36 : part kit data 2 1 1 [6, 33, 144] (win p32_19 35 1) 365375452889233454602269253188984833127974174884 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_19Join_18_36 : part kit data 2 1 1 [6, 33, 144] (win p32_19 18 18) 7296786200884170204894222781142134814097197332735 = true :=
  splitPart (i:=18) (n:=17) (m:=1) block3211_19_18_35 block3211_19_35_36 (by decide +kernel)
theorem block3211_19Join_0_36 : part kit data 2 1 1 [6, 33, 144] (win p32_19 0 36) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=18) (m:=18) block3211_19_0_18 block3211_19Join_18_36 (by decide +kernel)
theorem head3211_19 : [[6, 33, 144]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_19) (n:=36) (by decide +kernel) block3211_19Join_0_36) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_19Unit : (win reps3 19 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 19 1 = [[6, 33, 144]] by decide +kernel]
  exact head3211_19

end EFL13M33Three.QuadNine.OddFour.Tables.Y5
set_option Elab.async false

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_20_0_16 : part kit data 2 1 1 [6, 33, 192] (win p32_20 0 16) 10360583884134014798572456359895692770313093709815 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_20_16_33 : part kit data 2 1 1 [6, 33, 192] (win p32_20 16 17) 10615051038784010630330808602497137792882306952639 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_20_33_38 : part kit data 2 1 1 [6, 33, 192] (win p32_20 33 5) 17127953546621391267520793745714667397138399143303 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_20Join_16_38 : part kit data 2 1 1 [6, 33, 192] (win p32_20 16 22) 23358321266089967631982538408254040778708755656127 = true :=
  splitPart (i:=16) (n:=17) (m:=5) block3211_20_16_33 block3211_20_33_38 (by decide +kernel)
theorem block3211_20Join_0_38 : part kit data 2 1 1 [6, 33, 192] (win p32_20 0 38) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=16) (m:=22) block3211_20_0_16 block3211_20Join_16_38 (by decide +kernel)
theorem head3211_20 : [[6, 33, 192]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_20) (n:=38) (by decide +kernel) block3211_20Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_20Unit : (win reps3 20 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 20 1 = [[6, 33, 192]] by decide +kernel]
  exact head3211_20
theorem block3211_21_0_18 : part kit data 2 1 1 [6, 33, 264] (win p32_21 0 18) 18934578373812314646121426040757845260548940625919 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_21_18_35 : part kit data 2 1 1 [6, 33, 264] (win p32_21 18 17) 10663936195365775754964709883991646205043013548991 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_21Join_0_35 : part kit data 2 1 1 [6, 33, 264] (win p32_21 0 35) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=18) (m:=17) block3211_21_0_18 block3211_21_18_35 (by decide +kernel)
theorem head3211_21 : [[6, 33, 264]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_21) (n:=35) (by decide +kernel) block3211_21Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_21Unit : (win reps3 21 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 21 1 = [[6, 33, 264]] by decide +kernel]
  exact head3211_21
theorem block3211_22_0_17 : part kit data 2 1 1 [6, 48, 72] (win p32_22 0 17) 16755154720562589063850156264710256396078547992575 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_22_17_33 : part kit data 2 1 1 [6, 48, 72] (win p32_22 17 16) 6724878016511699070833868791570463453712172574047 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_22_33_34 : part kit data 2 1 1 [6, 48, 72] (win p32_22 33 1) 1630743396312998243760962853906869675181998080 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_22Join_17_34 : part kit data 2 1 1 [6, 48, 72] (win p32_22 17 17) 6725056422473292994893714278300755638418074625375 = true :=
  splitPart (i:=17) (n:=16) (m:=1) block3211_22_17_33 block3211_22_33_34 (by decide +kernel)
theorem block3211_22Join_0_34 : part kit data 2 1 1 [6, 48, 72] (win p32_22 0 34) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=17) block3211_22_0_17 block3211_22Join_17_34 (by decide +kernel)
theorem head3211_22 : [[6, 48, 72]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_22) (n:=34) (by decide +kernel) block3211_22Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_22Unit : (win reps3 22 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 22 1 = [[6, 48, 72]] by decide +kernel]
  exact head3211_22
theorem block3211_23_0_17 : part kit data 2 1 1 [6, 48, 192] (win p32_23 0 17) 19132636202658040873229551464425390748299058216885 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_23_17_33 : part kit data 2 1 1 [6, 48, 192] (win p32_23 17 16) 7550372686769116565294733115293462379766833609087 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_23_33_37 : part kit data 2 1 1 [6, 48, 192] (win p32_23 33 4) 4116996498209158913835423912099423425759508590020 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_23Join_17_37 : part kit data 2 1 1 [6, 48, 192] (win p32_23 17 20) 11667369009732856504705643530123161377019708571135 = true :=
  splitPart (i:=17) (n:=16) (m:=4) block3211_23_17_33 block3211_23_33_37 (by decide +kernel)
theorem block3211_23Join_0_37 : part kit data 2 1 1 [6, 48, 192] (win p32_23 0 37) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=20) block3211_23_0_17 block3211_23Join_17_37 (by decide +kernel)
theorem head3211_23 : [[6, 48, 192]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_23) (n:=37) (by decide +kernel) block3211_23Join_0_37) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_23Unit : (win reps3 23 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 23 1 = [[6, 48, 192]] by decide +kernel]
  exact head3211_23
theorem block3211_24_0_16 : part kit data 2 1 1 [6, 48, 264] (win p32_24 0 16) 22600010658417132710796303177075733446851848830975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_24_16_32 : part kit data 2 1 1 [6, 48, 264] (win p32_24 16 16) 7203809528877329085184712278607971930147145869119 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_24_32_35 : part kit data 2 1 1 [6, 48, 264] (win p32_24 32 3) 17543734260302075354500618670811787509502911206980 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_24Join_16_35 : part kit data 2 1 1 [6, 48, 264] (win p32_24 16 19) 18895822627524552430814205449846224824108681230207 = true :=
  splitPart (i:=16) (n:=16) (m:=3) block3211_24_16_32 block3211_24_32_35 (by decide +kernel)
theorem block3211_24Join_0_35 : part kit data 2 1 1 [6, 48, 264] (win p32_24 0 35) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=16) (m:=19) block3211_24_0_16 block3211_24Join_16_35 (by decide +kernel)
theorem head3211_24 : [[6, 48, 264]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_24) (n:=35) (by decide +kernel) block3211_24Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_24Unit : (win reps3 24 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 24 1 = [[6, 48, 264]] by decide +kernel]
  exact head3211_24

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_25_0_15 : part kit data 2 1 1 [6, 192, 288] (win p32_25 0 15) 20751116638256927144282812762110361742662170542061 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_25_15_31 : part kit data 2 1 1 [6, 192, 288] (win p32_25 15 16) 14123575494720831507036670997107011855431950006207 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_25_31_39 : part kit data 2 1 1 [6, 192, 288] (win p32_25 31 8) 21124084736140486150118631651241145741120002438574 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_25Join_15_39 : part kit data 2 1 1 [6, 192, 288] (win p32_25 15 24) 23372245781917967750213140763811645666751917455295 = true :=
  splitPart (i:=15) (n:=16) (m:=8) block3211_25_15_31 block3211_25_31_39 (by decide +kernel)
theorem block3211_25Join_0_39 : part kit data 2 1 1 [6, 192, 288] (win p32_25 0 39) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=15) (m:=24) block3211_25_0_15 block3211_25Join_15_39 (by decide +kernel)
theorem head3211_25 : [[6, 192, 288]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_25) (n:=39) (by decide +kernel) block3211_25Join_0_39) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_25Unit : (win reps3 25 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 25 1 = [[6, 192, 288]] by decide +kernel]
  exact head3211_25
theorem block3211_26_0_17 : part kit data 2 1 1 [10, 20, 33] (win p32_26 0 17) 11600411996458467403886396516598644964159189876663 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_26_17_32 : part kit data 2 1 1 [10, 20, 33] (win p32_26 17 15) 13252261854995151912560244360292991179354352233967 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_26Join_0_32 : part kit data 2 1 1 [10, 20, 33] (win p32_26 0 32) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=15) block3211_26_0_17 block3211_26_17_32 (by decide +kernel)
theorem head3211_26 : [[10, 20, 33]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_26) (n:=32) (by decide +kernel) block3211_26Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_26Unit : (win reps3 26 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 26 1 = [[10, 20, 33]] by decide +kernel]
  exact head3211_26
theorem block3211_27_0_17 : part kit data 2 1 1 [10, 20, 65] (win p32_27 0 17) 8571447847715162632103605121855309987013528582143 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_27_17_34 : part kit data 2 1 1 [10, 20, 65] (win p32_27 17 17) 2208573679045771718775461114639644617774060846278 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_27_34_39 : part kit data 2 1 1 [10, 20, 65] (win p32_27 34 5) 14844806099317545058343035826886806588638063574017 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_27Join_17_39 : part kit data 2 1 1 [10, 20, 65] (win p32_27 17 22) 17051952514337049251745175370896337092249361693895 = true :=
  splitPart (i:=17) (n:=17) (m:=5) block3211_27_17_34 block3211_27_34_39 (by decide +kernel)
theorem block3211_27Join_0_39 : part kit data 2 1 1 [10, 20, 65] (win p32_27 0 39) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=22) block3211_27_0_17 block3211_27Join_17_39 (by decide +kernel)
theorem head3211_27 : [[10, 20, 65]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_27) (n:=39) (by decide +kernel) block3211_27Join_0_39) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_27Unit : (win reps3 27 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 27 1 = [[10, 20, 65]] by decide +kernel]
  exact head3211_27
theorem block3211_28_0_17 : part kit data 2 1 1 [10, 20, 192] (win p32_28 0 17) 11609510157132387703034015026716102864021017787391 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_28_17_32 : part kit data 2 1 1 [10, 20, 192] (win p32_28 17 15) 13418972994008068887031046410580417712187313749951 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_28Join_0_32 : part kit data 2 1 1 [10, 20, 192] (win p32_28 0 32) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=15) block3211_28_0_17 block3211_28_17_32 (by decide +kernel)
theorem head3211_28 : [[10, 20, 192]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_28) (n:=32) (by decide +kernel) block3211_28Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_28Unit : (win reps3 28 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 28 1 = [[10, 20, 192]] by decide +kernel]
  exact head3211_28
theorem block3211_29_0_17 : part kit data 2 1 1 [10, 20, 288] (win p32_29 0 17) 7375613953438850551032597844436466168344663029607 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_29_17_34 : part kit data 2 1 1 [10, 20, 288] (win p32_29 17 17) 17534871884980728273683492151321905700918017261567 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_29Join_0_34 : part kit data 2 1 1 [10, 20, 288] (win p32_29 0 34) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=17) block3211_29_0_17 block3211_29_17_34 (by decide +kernel)
theorem head3211_29 : [[10, 20, 288]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_29) (n:=34) (by decide +kernel) block3211_29Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_29Unit : (win reps3 29 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 29 1 = [[10, 20, 288]] by decide +kernel]
  exact head3211_29

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_30_0_17 : part kit data 2 1 1 [10, 33, 68] (win p32_30 0 17) 1498472682019139826599465015563363595821840334711 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_30_17_34 : part kit data 2 1 1 [10, 33, 68] (win p32_30 17 17) 21908581016518580039692864540055097709732957037503 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_30Join_0_34 : part kit data 2 1 1 [10, 33, 68] (win p32_30 0 34) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=17) block3211_30_0_17 block3211_30_17_34 (by decide +kernel)
theorem head3211_30 : [[10, 33, 68]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_30) (n:=34) (by decide +kernel) block3211_30Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_30Unit : (win reps3 30 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 30 1 = [[10, 33, 68]] by decide +kernel]
  exact head3211_30
theorem block3211_31_0_18 : part kit data 2 1 1 [10, 33, 192] (win p32_31 0 18) 23028659613050077094015573546369552948578266087359 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_31_18_35 : part kit data 2 1 1 [10, 33, 192] (win p32_31 18 17) 4739871539797213710662799270644150947377918630221 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_31Join_0_35 : part kit data 2 1 1 [10, 33, 192] (win p32_31 0 35) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=18) (m:=17) block3211_31_0_18 block3211_31_18_35 (by decide +kernel)
theorem head3211_31 : [[10, 33, 192]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_31) (n:=35) (by decide +kernel) block3211_31Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_31Unit : (win reps3 31 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 31 1 = [[10, 33, 192]] by decide +kernel]
  exact head3211_31
theorem block3211_32_0_17 : part kit data 2 1 1 [10, 36, 65] (win p32_32 0 17) 2853318446673477138092829561367492418979437182815 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_32_17_31 : part kit data 2 1 1 [10, 36, 65] (win p32_32 17 14) 20633470401265716537890077109004194321848539021039 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_32Join_0_31 : part kit data 2 1 1 [10, 36, 65] (win p32_32 0 31) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=14) block3211_32_0_17 block3211_32_17_31 (by decide +kernel)
theorem head3211_32 : [[10, 36, 65]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_32) (n:=31) (by decide +kernel) block3211_32Join_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_32Unit : (win reps3 32 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 32 1 = [[10, 36, 65]] by decide +kernel]
  exact head3211_32
theorem block3211_33_0_17 : part kit data 2 1 1 [10, 36, 129] (win p32_33 0 17) 14486782418334247175049439568553437722202510063103 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_33_17_34 : part kit data 2 1 1 [10, 36, 129] (win p32_33 17 17) 9082998032896327865868929242812473974957503676287 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_33Join_0_34 : part kit data 2 1 1 [10, 36, 129] (win p32_33 0 34) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=17) block3211_33_0_17 block3211_33_17_34 (by decide +kernel)
theorem head3211_33 : [[10, 36, 129]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_33) (n:=34) (by decide +kernel) block3211_33Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_33Unit : (win reps3 33 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 33 1 = [[10, 36, 129]] by decide +kernel]
  exact head3211_33
theorem block3211_34_0_16 : part kit data 2 1 1 [10, 36, 144] (win p32_34 0 16) 23144524488593049375796684579790183189519049687039 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_34_16_33 : part kit data 2 1 1 [10, 36, 144] (win p32_34 16 17) 1460958837953006643723575380516730939555836247807 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_34_33_34 : part kit data 2 1 1 [10, 36, 144] (win p32_34 33 1) 2923449289569431866760766785346586669053863272708 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_34Join_16_34 : part kit data 2 1 1 [10, 36, 144] (win p32_34 16 18) 4384318924538653584119528086026320030718846484479 = true :=
  splitPart (i:=16) (n:=17) (m:=1) block3211_34_16_33 block3211_34_33_34 (by decide +kernel)
theorem block3211_34Join_0_34 : part kit data 2 1 1 [10, 36, 144] (win p32_34 0 34) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=16) (m:=18) block3211_34_0_16 block3211_34Join_16_34 (by decide +kernel)
theorem head3211_34 : [[10, 36, 144]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_34) (n:=34) (by decide +kernel) block3211_34Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_34Unit : (win reps3 34 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 34 1 = [[10, 36, 144]] by decide +kernel]
  exact head3211_34

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_35_0_17 : part kit data 2 1 1 [10, 36, 192] (win p32_35 0 17) 4848730216844588978865683791043864054472010891262 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_35_17_34 : part kit data 2 1 1 [10, 36, 192] (win p32_35 17 17) 22697151647627888665161169558793973948638888460191 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_35_34_36 : part kit data 2 1 1 [10, 36, 192] (win p32_35 34 2) 228359630836277949033002782983462716912406506496 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_35Join_17_36 : part kit data 2 1 1 [10, 36, 192] (win p32_35 17 19) 22925511278460842246130495389463756896375575412639 = true :=
  splitPart (i:=17) (n:=17) (m:=2) block3211_35_17_34 block3211_35_34_36 (by decide +kernel)
theorem block3211_35Join_0_36 : part kit data 2 1 1 [10, 36, 192] (win p32_35 0 36) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=19) block3211_35_0_17 block3211_35Join_17_36 (by decide +kernel)
theorem head3211_35 : [[10, 36, 192]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_35) (n:=36) (by decide +kernel) block3211_35Join_0_36) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_35Unit : (win reps3 35 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 35 1 = [[10, 36, 192]] by decide +kernel]
  exact head3211_35
theorem block3211_36_0_17 : part kit data 2 1 1 [10, 36, 257] (win p32_36 0 17) 14008415332706433411054446479061953309014186983389 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_36_17_34 : part kit data 2 1 1 [10, 36, 257] (win p32_36 17 17) 10945584721129417743042768065415622610121978762943 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_36_34_35 : part kit data 2 1 1 [10, 36, 257] (win p32_36 34 1) 1472919967323024365021471966427936943757989259264 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_36Join_17_35 : part kit data 2 1 1 [10, 36, 257] (win p32_36 17 18) 10957002702671066071128496412529582810059444289215 = true :=
  splitPart (i:=17) (n:=17) (m:=1) block3211_36_17_34 block3211_36_34_35 (by decide +kernel)
theorem block3211_36Join_0_35 : part kit data 2 1 1 [10, 36, 257] (win p32_36 0 35) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=18) block3211_36_0_17 block3211_36Join_17_35 (by decide +kernel)
theorem head3211_36 : [[10, 36, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_36) (n:=35) (by decide +kernel) block3211_36Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_36Unit : (win reps3 36 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 36 1 = [[10, 36, 257]] by decide +kernel]
  exact head3211_36
theorem block3211_37_0_17 : part kit data 2 1 1 [10, 65, 144] (win p32_37 0 17) 14171384635424065641212926510041755302875903262655 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_37_17_32 : part kit data 2 1 1 [10, 65, 144] (win p32_37 17 15) 10126131056785507187946313254751274431286755892991 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_37Join_0_32 : part kit data 2 1 1 [10, 65, 144] (win p32_37 0 32) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=15) block3211_37_0_17 block3211_37_17_32 (by decide +kernel)
theorem head3211_37 : [[10, 65, 144]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_37) (n:=32) (by decide +kernel) block3211_37Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_37Unit : (win reps3 37 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 37 1 = [[10, 65, 144]] by decide +kernel]
  exact head3211_37
theorem block3211_38_0_16 : part kit data 2 1 1 [10, 65, 288] (win p32_38 0 16) 12602527191944950397232224639588221397061498552319 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_38_16_32 : part kit data 2 1 1 [10, 65, 288] (win p32_38 16 16) 11565166105892846093912122965435275358224140730317 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_38Join_0_32 : part kit data 2 1 1 [10, 65, 288] (win p32_38 0 32) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=16) (m:=16) block3211_38_0_16 block3211_38_16_32 (by decide +kernel)
theorem head3211_38 : [[10, 65, 288]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_38) (n:=32) (by decide +kernel) block3211_38Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_38Unit : (win reps3 38 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 38 1 = [[10, 65, 288]] by decide +kernel]
  exact head3211_38
theorem block3211_39_0_17 : part kit data 2 1 1 [10, 68, 144] (win p32_39 0 17) 12365718429773221872167869619865335330612044038143 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_39_17_35 : part kit data 2 1 1 [10, 68, 144] (win p32_39 17 18) 11680592239294390509672158753450174919937358688238 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_39Join_0_35 : part kit data 2 1 1 [10, 68, 144] (win p32_39 0 35) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=18) block3211_39_0_17 block3211_39_17_35 (by decide +kernel)
theorem head3211_39 : [[10, 68, 144]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_39) (n:=35) (by decide +kernel) block3211_39Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_39Unit : (win reps3 39 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 39 1 = [[10, 68, 144]] by decide +kernel]
  exact head3211_39

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_40_0_18 : part kit data 2 1 1 [10, 68, 257] (win p32_40 0 18) 2140141020872926419238223427872464906835766279103 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_40_18_34 : part kit data 2 1 1 [10, 68, 257] (win p32_40 18 16) 22718413063115817663793709528368026212947582119927 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_40Join_0_34 : part kit data 2 1 1 [10, 68, 257] (win p32_40 0 34) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=18) (m:=16) block3211_40_0_18 block3211_40_18_34 (by decide +kernel)
theorem head3211_40 : [[10, 68, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_40) (n:=34) (by decide +kernel) block3211_40Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_40Unit : (win reps3 40 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 40 1 = [[10, 68, 257]] by decide +kernel]
  exact head3211_40
theorem block3211_41_0_16 : part kit data 2 1 1 [10, 68, 288] (win p32_41 0 16) 3719560772413925479106552813784353514499197566847 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_41_16_32 : part kit data 2 1 1 [10, 68, 288] (win p32_41 16 16) 13114145298032438576956636265787273848362948394991 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_41_32_41 : part kit data 2 1 1 [10, 68, 288] (win p32_41 32 9) 7383908392916402099541486513881209358477839904621 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_41Join_16_41 : part kit data 2 1 1 [10, 68, 288] (win p32_41 16 25) 20446661188024227891124390026955648321823932252143 = true :=
  splitPart (i:=16) (n:=16) (m:=9) block3211_41_16_32 block3211_41_32_41 (by decide +kernel)
theorem block3211_41Join_0_41 : part kit data 2 1 1 [10, 68, 288] (win p32_41 0 41) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=16) (m:=25) block3211_41_0_16 block3211_41Join_16_41 (by decide +kernel)
theorem head3211_41 : [[10, 68, 288]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_41) (n:=41) (by decide +kernel) block3211_41Join_0_41) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_41Unit : (win reps3 41 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 41 1 = [[10, 68, 288]] by decide +kernel]
  exact head3211_41
theorem block3211_42_0_17 : part kit data 2 1 1 [10, 192, 257] (win p32_42 0 17) 5214401160392080794796837105815624436198287081455 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_42_17_34 : part kit data 2 1 1 [10, 192, 257] (win p32_42 17 17) 22646901060535099821564566101936705581721512163647 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_42Join_0_34 : part kit data 2 1 1 [10, 192, 257] (win p32_42 0 34) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=17) block3211_42_0_17 block3211_42_17_34 (by decide +kernel)
theorem head3211_42 : [[10, 192, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_42) (n:=34) (by decide +kernel) block3211_42Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_42Unit : (win reps3 42 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 42 1 = [[10, 192, 257]] by decide +kernel]
  exact head3211_42
theorem block3211_43_0_17 : part kit data 2 1 1 [10, 192, 288] (win p32_43 0 17) 16052852227109870303114436053011123376119819010023 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_43_17_33 : part kit data 2 1 1 [10, 192, 288] (win p32_43 17 16) 18533702437283827765997234923896821438201110233055 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_43_33_34 : part kit data 2 1 1 [10, 192, 288] (win p32_43 33 1) 13164932717519773942963333825975698334239160271106 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_43Join_17_34 : part kit data 2 1 1 [10, 192, 288] (win p32_43 17 17) 19995204074614730684200919757793696079673965707231 = true :=
  splitPart (i:=17) (n:=16) (m:=1) block3211_43_17_33 block3211_43_33_34 (by decide +kernel)
theorem block3211_43Join_0_34 : part kit data 2 1 1 [10, 192, 288] (win p32_43 0 34) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=17) block3211_43_0_17 block3211_43Join_17_34 (by decide +kernel)
theorem head3211_43 : [[10, 192, 288]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_43) (n:=34) (by decide +kernel) block3211_43Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_43Unit : (win reps3 43 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 43 1 = [[10, 192, 288]] by decide +kernel]
  exact head3211_43
theorem block3211_44_0_17 : part kit data 2 1 1 [33, 68, 130] (win p32_44 0 17) 13508609208628084939700600591253489599497501671415 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_44_17_34 : part kit data 2 1 1 [33, 68, 130] (win p32_44 17 17) 11382656453460234113437766444272729664660562848766 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_44Join_0_34 : part kit data 2 1 1 [33, 68, 130] (win p32_44 0 34) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=17) block3211_44_0_17 block3211_44_17_34 (by decide +kernel)
theorem head3211_44 : [[33, 68, 130]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_44) (n:=34) (by decide +kernel) block3211_44Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_44Unit : (win reps3 44 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 44 1 = [[33, 68, 130]] by decide +kernel]
  exact head3211_44

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_45_0_17 : part kit data 2 1 1 [33, 68, 144] (win p32_45 0 17) 16746019325070746639354653760033030926325273067007 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_45_17_34 : part kit data 2 1 1 [33, 68, 144] (win p32_45 17 17) 10934791029861782635019571245322570842279594965998 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_45_34_38 : part kit data 2 1 1 [33, 68, 144] (win p32_45 34 4) 734459112454536569955039375183468904175524521096 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_45Join_17_38 : part kit data 2 1 1 [33, 68, 144] (win p32_45 17 21) 11669154656361890409188588872238593774442802986990 = true :=
  splitPart (i:=17) (n:=17) (m:=4) block3211_45_17_34 block3211_45_34_38 (by decide +kernel)
theorem block3211_45Join_0_38 : part kit data 2 1 1 [33, 68, 144] (win p32_45 0 38) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=21) block3211_45_0_17 block3211_45Join_17_38 (by decide +kernel)
theorem head3211_45 : [[33, 68, 144]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_45) (n:=38) (by decide +kernel) block3211_45Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_45Unit : (win reps3 45 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 45 1 = [[33, 68, 144]] by decide +kernel]
  exact head3211_45
theorem block3211_46_0_16 : part kit data 2 1 1 [33, 68, 258] (win p32_46 0 16) 12248489058851283146361317610832284388308807581687 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_46_16_33 : part kit data 2 1 1 [33, 68, 258] (win p32_46 16 17) 10338980798704283456730608016386475861263999052079 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_46_33_37 : part kit data 2 1 1 [33, 68, 258] (win p32_46 33 4) 981961135259860628779281187367439941960003026982 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_46Join_16_37 : part kit data 2 1 1 [33, 68, 258] (win p32_46 16 21) 11320927299078834540783242016127911383525628127535 = true :=
  splitPart (i:=16) (n:=17) (m:=4) block3211_46_16_33 block3211_46_33_37 (by decide +kernel)
theorem block3211_46Join_0_37 : part kit data 2 1 1 [33, 68, 258] (win p32_46 0 37) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=16) (m:=21) block3211_46_0_16 block3211_46Join_16_37 (by decide +kernel)
theorem head3211_46 : [[33, 68, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_46) (n:=37) (by decide +kernel) block3211_46Join_0_37) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_46Unit : (win reps3 46 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 46 1 = [[33, 68, 258]] by decide +kernel]
  exact head3211_46
theorem block3211_47_0_17 : part kit data 2 1 1 [33, 68, 264] (win p32_47 0 17) 14465266816289061194707860777057729934957301596159 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_47_17_33 : part kit data 2 1 1 [33, 68, 264] (win p32_47 17 16) 9309833535410889363539421417369436685913240367087 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_47Join_0_33 : part kit data 2 1 1 [33, 68, 264] (win p32_47 0 33) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=16) block3211_47_0_17 block3211_47_17_33 (by decide +kernel)
theorem head3211_47 : [[33, 68, 264]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_47) (n:=33) (by decide +kernel) block3211_47Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_47Unit : (win reps3 47 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 47 1 = [[33, 68, 264]] by decide +kernel]
  exact head3211_47
theorem block3211_48_0_17 : part kit data 2 1 1 [33, 72, 130] (win p32_48 0 17) 13150655162869075611126795185979461308311383572447 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_48_17_34 : part kit data 2 1 1 [33, 72, 130] (win p32_48 17 17) 10450647550363843576275227203824324366784787232686 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_48Join_0_34 : part kit data 2 1 1 [33, 72, 130] (win p32_48 0 34) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=17) block3211_48_0_17 block3211_48_17_34 (by decide +kernel)
theorem head3211_48 : [[33, 72, 130]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_48) (n:=34) (by decide +kernel) block3211_48Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_48Unit : (win reps3 48 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 48 1 = [[33, 72, 130]] by decide +kernel]
  exact head3211_48
theorem block3211_49_0_17 : part kit data 2 1 1 [33, 72, 258] (win p32_49 0 17) 5416923350025089442820017482602933804358743080957 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_49_17_34 : part kit data 2 1 1 [33, 72, 258] (win p32_49 17 17) 10116326567599218593547569118010556532242461227843 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_49_34_35 : part kit data 2 1 1 [33, 72, 258] (win p32_49 34 1) 14615373185232211188843570159941256018873589170176 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_49Join_17_35 : part kit data 2 1 1 [33, 72, 258] (win p32_49 17 18) 21808339666246441939178285719780106210502309051203 = true :=
  splitPart (i:=17) (n:=17) (m:=1) block3211_49_17_34 block3211_49_34_35 (by decide +kernel)
theorem block3211_49Join_0_35 : part kit data 2 1 1 [33, 72, 258] (win p32_49 0 35) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=18) block3211_49_0_17 block3211_49Join_17_35 (by decide +kernel)
theorem head3211_49 : [[33, 72, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_49) (n:=35) (by decide +kernel) block3211_49Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_49Unit : (win reps3 49 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 49 1 = [[33, 72, 258]] by decide +kernel]
  exact head3211_49

end EFL13M33Three.QuadNine.OddFour.Tables.Y5
set_option Elab.async false

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_50_0_17 : part kit data 2 1 1 [33, 192, 258] (win p32_50 0 17) 17095138065681245394261322132415322795264243137775 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_50_17_33 : part kit data 2 1 1 [33, 192, 258] (win p32_50 17 16) 8800766781764469139909523773358832295791809162631 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_50_33_40 : part kit data 2 1 1 [33, 192, 258] (win p32_50 33 7) 10641992998902329416795939271395924772518290581330 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_50Join_17_40 : part kit data 2 1 1 [33, 192, 258] (win p32_50 17 23) 10673393110389666503759112791554404200839061106647 = true :=
  splitPart (i:=17) (n:=16) (m:=7) block3211_50_17_33 block3211_50_33_40 (by decide +kernel)
theorem block3211_50Join_0_40 : part kit data 2 1 1 [33, 192, 258] (win p32_50 0 40) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=23) block3211_50_0_17 block3211_50Join_17_40 (by decide +kernel)
theorem head3211_50 : [[33, 192, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_50) (n:=40) (by decide +kernel) block3211_50Join_0_40) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_50Unit : (win reps3 50 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 50 1 = [[33, 192, 258]] by decide +kernel]
  exact head3211_50
theorem block3211_51_0_18 : part kit data 2 1 1 [36, 72, 130] (win p32_51 0 18) 14432323942457543767058986318821924090488435507198 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_51_18_28 : part kit data 2 1 1 [36, 72, 130] (win p32_51 18 10) 10517013865370301154927239645393824268065432269951 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_51Join_0_28 : part kit data 2 1 1 [36, 72, 130] (win p32_51 0 28) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=18) (m:=10) block3211_51_0_18 block3211_51_18_28 (by decide +kernel)
theorem head3211_51 : [[36, 72, 130]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_51) (n:=28) (by decide +kernel) block3211_51Join_0_28) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_51Unit : (win reps3 51 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 51 1 = [[36, 72, 130]] by decide +kernel]
  exact head3211_51
theorem block3211_52_0_16 : part kit data 2 1 1 [36, 72, 144] (win p32_52 0 16) 20017823353724554527105826776999312565649874616319 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_52_16_33 : part kit data 2 1 1 [36, 72, 144] (win p32_52 16 17) 1452915874499128910338852990009425576214036934143 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_52_33_40 : part kit data 2 1 1 [36, 72, 144] (win p32_52 33 7) 3023730304807766075424466282752075578129049377514 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_52Join_16_40 : part kit data 2 1 1 [36, 72, 144] (win p32_52 16 24) 4384499500141944979684477318357306627030602678271 = true :=
  splitPart (i:=16) (n:=17) (m:=7) block3211_52_16_33 block3211_52_33_40 (by decide +kernel)
theorem block3211_52Join_0_40 : part kit data 2 1 1 [36, 72, 144] (win p32_52 0 40) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=16) (m:=24) block3211_52_0_16 block3211_52Join_16_40 (by decide +kernel)
theorem head3211_52 : [[36, 72, 144]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_52) (n:=40) (by decide +kernel) block3211_52Join_0_40) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_52Unit : (win reps3 52 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 52 1 = [[36, 72, 144]] by decide +kernel]
  exact head3211_52
theorem block3211_53_0_16 : part kit data 2 1 1 [36, 192, 258] (win p32_53 0 16) 11160020113051941062062967448221495702765833289711 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_53_16_31 : part kit data 2 1 1 [36, 192, 258] (win p32_53 16 15) 4608814516767532535791848076699762122697615372095 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_53_31_36 : part kit data 2 1 1 [36, 192, 258] (win p32_53 31 5) 16581518385665642719888045073926397597482119603023 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_53Join_16_36 : part kit data 2 1 1 [36, 192, 258] (win p32_53 16 20) 16804400742744437417615311406714252084435443543935 = true :=
  splitPart (i:=16) (n:=15) (m:=5) block3211_53_16_31 block3211_53_31_36 (by decide +kernel)
theorem block3211_53Join_0_36 : part kit data 2 1 1 [36, 192, 258] (win p32_53 0 36) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=16) (m:=20) block3211_53_0_16 block3211_53Join_16_36 (by decide +kernel)
theorem head3211_53 : [[36, 192, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_53) (n:=36) (by decide +kernel) block3211_53Join_0_36) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_53Unit : (win reps3 53 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 53 1 = [[36, 192, 258]] by decide +kernel]
  exact head3211_53
theorem block3211_54_0_16 : part kit data 2 1 1 [36, 192, 264] (win p32_54 0 16) 23079771689106149113181471123345821587067801419775 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_54_16_33 : part kit data 2 1 1 [36, 192, 264] (win p32_54 16 17) 10731731860025724791410593832828672516482792349662 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_54_33_34 : part kit data 2 1 1 [36, 192, 264] (win p32_54 33 1) 6028694253995967746239163760335194591827429688192 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_54Join_16_34 : part kit data 2 1 1 [36, 192, 264] (win p32_54 16 18) 10914419564692088954260269070625115026563866222558 = true :=
  splitPart (i:=16) (n:=17) (m:=1) block3211_54_16_33 block3211_54_33_34 (by decide +kernel)
theorem block3211_54Join_0_34 : part kit data 2 1 1 [36, 192, 264] (win p32_54 0 34) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=16) (m:=18) block3211_54_0_16 block3211_54Join_16_34 (by decide +kernel)
theorem head3211_54 : [[36, 192, 264]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_54) (n:=34) (by decide +kernel) block3211_54Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_54Unit : (win reps3 54 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 54 1 = [[36, 192, 264]] by decide +kernel]
  exact head3211_54

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book3211Join_1_3 : (win reps3 1 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head3211_1Unit head3211_2Unit
theorem book3211Join_0_3 : (win reps3 0 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head3211_0Unit book3211Join_1_3
theorem book3211Join_4_6 : (win reps3 4 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=4) (n:=1) (m:=1) head3211_4Unit head3211_5Unit
theorem book3211Join_3_6 : (win reps3 3 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=3) (n:=1) (m:=2) head3211_3Unit book3211Join_4_6
theorem book3211Join_0_6 : (win reps3 0 6).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=3) (m:=3) book3211Join_0_3 book3211Join_3_6
theorem book3211Join_7_9 : (win reps3 7 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=7) (n:=1) (m:=1) head3211_7Unit head3211_8Unit
theorem book3211Join_6_9 : (win reps3 6 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=6) (n:=1) (m:=2) head3211_6Unit book3211Join_7_9
theorem book3211Join_9_11 : (win reps3 9 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=9) (n:=1) (m:=1) head3211_9Unit head3211_10Unit
theorem book3211Join_11_13 : (win reps3 11 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=11) (n:=1) (m:=1) head3211_11Unit head3211_12Unit
theorem book3211Join_9_13 : (win reps3 9 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=9) (n:=2) (m:=2) book3211Join_9_11 book3211Join_11_13
theorem book3211Join_6_13 : (win reps3 6 7).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=6) (n:=3) (m:=4) book3211Join_6_9 book3211Join_9_13
theorem book3211Join_0_13 : (win reps3 0 13).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=6) (m:=7) book3211Join_0_6 book3211Join_6_13
theorem book3211Join_14_16 : (win reps3 14 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=14) (n:=1) (m:=1) head3211_14Unit head3211_15Unit
theorem book3211Join_13_16 : (win reps3 13 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=13) (n:=1) (m:=2) head3211_13Unit book3211Join_14_16
theorem book3211Join_16_18 : (win reps3 16 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=16) (n:=1) (m:=1) head3211_16Unit head3211_17Unit
theorem book3211Join_18_20 : (win reps3 18 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=18) (n:=1) (m:=1) head3211_18Unit head3211_19Unit
theorem book3211Join_16_20 : (win reps3 16 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=16) (n:=2) (m:=2) book3211Join_16_18 book3211Join_18_20
theorem book3211Join_13_20 : (win reps3 13 7).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=13) (n:=3) (m:=4) book3211Join_13_16 book3211Join_16_20
theorem book3211Join_21_23 : (win reps3 21 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=21) (n:=1) (m:=1) head3211_21Unit head3211_22Unit
theorem book3211Join_20_23 : (win reps3 20 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=20) (n:=1) (m:=2) head3211_20Unit book3211Join_21_23
theorem book3211Join_23_25 : (win reps3 23 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=23) (n:=1) (m:=1) head3211_23Unit head3211_24Unit
theorem book3211Join_25_27 : (win reps3 25 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=25) (n:=1) (m:=1) head3211_25Unit head3211_26Unit
theorem book3211Join_23_27 : (win reps3 23 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=23) (n:=2) (m:=2) book3211Join_23_25 book3211Join_25_27
theorem book3211Join_20_27 : (win reps3 20 7).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=20) (n:=3) (m:=4) book3211Join_20_23 book3211Join_23_27
theorem book3211Join_13_27 : (win reps3 13 14).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=13) (n:=7) (m:=7) book3211Join_13_20 book3211Join_20_27
theorem book3211Join_0_27 : (win reps3 0 27).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=13) (m:=14) book3211Join_0_13 book3211Join_13_27
theorem book3211Join_28_30 : (win reps3 28 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=28) (n:=1) (m:=1) head3211_28Unit head3211_29Unit
theorem book3211Join_27_30 : (win reps3 27 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=27) (n:=1) (m:=2) head3211_27Unit book3211Join_28_30
theorem book3211Join_30_32 : (win reps3 30 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=30) (n:=1) (m:=1) head3211_30Unit head3211_31Unit
theorem book3211Join_32_34 : (win reps3 32 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=32) (n:=1) (m:=1) head3211_32Unit head3211_33Unit
theorem book3211Join_30_34 : (win reps3 30 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=30) (n:=2) (m:=2) book3211Join_30_32 book3211Join_32_34
theorem book3211Join_27_34 : (win reps3 27 7).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=27) (n:=3) (m:=4) book3211Join_27_30 book3211Join_30_34
theorem book3211Join_35_37 : (win reps3 35 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=35) (n:=1) (m:=1) head3211_35Unit head3211_36Unit
theorem book3211Join_34_37 : (win reps3 34 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=34) (n:=1) (m:=2) head3211_34Unit book3211Join_35_37
theorem book3211Join_37_39 : (win reps3 37 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=37) (n:=1) (m:=1) head3211_37Unit head3211_38Unit
theorem book3211Join_39_41 : (win reps3 39 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=39) (n:=1) (m:=1) head3211_39Unit head3211_40Unit
theorem book3211Join_37_41 : (win reps3 37 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=37) (n:=2) (m:=2) book3211Join_37_39 book3211Join_39_41
theorem book3211Join_34_41 : (win reps3 34 7).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=34) (n:=3) (m:=4) book3211Join_34_37 book3211Join_37_41
theorem book3211Join_27_41 : (win reps3 27 14).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=27) (n:=7) (m:=7) book3211Join_27_34 book3211Join_34_41
theorem book3211Join_42_44 : (win reps3 42 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=42) (n:=1) (m:=1) head3211_42Unit head3211_43Unit
theorem book3211Join_41_44 : (win reps3 41 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=41) (n:=1) (m:=2) head3211_41Unit book3211Join_42_44
theorem book3211Join_44_46 : (win reps3 44 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=44) (n:=1) (m:=1) head3211_44Unit head3211_45Unit
theorem book3211Join_46_48 : (win reps3 46 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=46) (n:=1) (m:=1) head3211_46Unit head3211_47Unit
theorem book3211Join_44_48 : (win reps3 44 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=44) (n:=2) (m:=2) book3211Join_44_46 book3211Join_46_48
theorem book3211Join_41_48 : (win reps3 41 7).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=41) (n:=3) (m:=4) book3211Join_41_44 book3211Join_44_48
theorem book3211Join_49_51 : (win reps3 49 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=49) (n:=1) (m:=1) head3211_49Unit head3211_50Unit
theorem book3211Join_48_51 : (win reps3 48 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=48) (n:=1) (m:=2) head3211_48Unit book3211Join_49_51
theorem book3211Join_51_53 : (win reps3 51 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=51) (n:=1) (m:=1) head3211_51Unit head3211_52Unit
theorem book3211Join_53_55 : (win reps3 53 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=53) (n:=1) (m:=1) head3211_53Unit head3211_54Unit
theorem book3211Join_51_55 : (win reps3 51 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=51) (n:=2) (m:=2) book3211Join_51_53 book3211Join_53_55
theorem book3211Join_48_55 : (win reps3 48 7).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=48) (n:=3) (m:=4) book3211Join_48_51 book3211Join_51_55
theorem book3211Join_41_55 : (win reps3 41 14).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=41) (n:=7) (m:=7) book3211Join_41_48 book3211Join_48_55
theorem book3211Join_27_55 : (win reps3 27 28).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=27) (n:=14) (m:=14) book3211Join_27_41 book3211Join_41_55
theorem book3211Join_0_55 : (win reps3 0 55).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=27) (m:=28) book3211Join_0_27 book3211Join_27_55
theorem book3211 : (kit.heads 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  endAll (xs:=reps3) (n:=55) (by decide +kernel) book3211Join_0_55

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_0_0_10 : part kit data 2 2 1 [3, 12] (win p22_0 0 10) 7027220898470109676535070505529909525860716844955 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_0_10_19 : part kit data 2 2 1 [3, 12] (win p22_0 10 9) 16356805298824378553101230979067493889352760356199 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_0Join_0_19 : part kit data 2 2 1 [3, 12] (win p22_0 0 19) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=10) (m:=9) block2221_0_0_10 block2221_0_10_19 (by decide +kernel)
theorem head2221_0 : [[3, 12]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_0) (n:=19) (by decide +kernel) block2221_0Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_0Unit : (win reps2 0 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 0 1 = [[3, 12]] by decide +kernel]
  exact head2221_0
theorem block2221_1_0_12 : part kit data 2 2 1 [3, 24] (win p22_1 0 12) 3552846353938640586726775967548974710323846932319 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_1_12_22 : part kit data 2 2 1 [3, 24] (win p22_1 12 10) 19831179843696088494271314496060804948939504532927 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_1Join_0_22 : part kit data 2 2 1 [3, 24] (win p22_1 0 22) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=10) block2221_1_0_12 block2221_1_12_22 (by decide +kernel)
theorem head2221_1 : [[3, 24]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_1) (n:=22) (by decide +kernel) block2221_1Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_1Unit : (win reps2 1 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 1 1 = [[3, 24]] by decide +kernel]
  exact head2221_1
theorem block2221_2_0_12 : part kit data 2 2 1 [3, 36] (win p22_2 0 12) 8724976897270781727124510109407296702213865077628 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_2_12_21 : part kit data 2 2 1 [3, 36] (win p22_2 12 9) 20505055849353756623468252206163585333105514547199 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_2Join_0_21 : part kit data 2 2 1 [3, 36] (win p22_2 0 21) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=9) block2221_2_0_12 block2221_2_12_21 (by decide +kernel)
theorem head2221_2 : [[3, 36]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_2) (n:=21) (by decide +kernel) block2221_2Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_2Unit : (win reps2 2 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 2 1 = [[3, 36]] by decide +kernel]
  exact head2221_2
theorem block2221_3_0_12 : part kit data 2 2 1 [3, 48] (win p22_3 0 12) 2020432527754462673243215998051281895280288624351 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_3_12_21 : part kit data 2 2 1 [3, 48] (win p22_3 12 9) 21546286949392646515447142378235926591670295852469 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_3Join_0_21 : part kit data 2 2 1 [3, 48] (win p22_3 0 21) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=9) block2221_3_0_12 block2221_3_12_21 (by decide +kernel)
theorem head2221_3 : [[3, 48]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_3) (n:=21) (by decide +kernel) block2221_3Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_3Unit : (win reps2 3 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 3 1 = [[3, 48]] by decide +kernel]
  exact head2221_3
theorem block2221_4_0_12 : part kit data 2 2 1 [3, 144] (win p22_4 0 12) 7033470373379813257449120045014634448933648846587 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_4_12_24 : part kit data 2 2 1 [3, 144] (win p22_4 12 12) 23292700448507392091460390774986912775756060801021 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_4Join_0_24 : part kit data 2 2 1 [3, 144] (win p22_4 0 24) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=12) block2221_4_0_12 block2221_4_12_24 (by decide +kernel)
theorem head2221_4 : [[3, 144]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_4) (n:=24) (by decide +kernel) block2221_4Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_4Unit : (win reps2 4 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 4 1 = [[3, 144]] by decide +kernel]
  exact head2221_4

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_5_0_11 : part kit data 2 2 1 [3, 192] (win p22_5 0 11) 1839841761441175901053064372183043144717223657469 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_5_11_24 : part kit data 2 2 1 [3, 192] (win p22_5 11 13) 21555602460973367542504676475105726697503178327870 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_5Join_0_24 : part kit data 2 2 1 [3, 192] (win p22_5 0 24) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=11) (m:=13) block2221_5_0_11 block2221_5_11_24 (by decide +kernel)
theorem head2221_5 : [[3, 192]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_5) (n:=24) (by decide +kernel) block2221_5Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_5Unit : (win reps2 5 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 5 1 = [[3, 192]] by decide +kernel]
  exact head2221_5
theorem block2221_6_0_10 : part kit data 2 2 1 [6, 24] (win p22_6 0 10) 1724429982368103718076702355010549491148003553453 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6_10_20 : part kit data 2 2 1 [6, 24] (win p22_6 10 10) 4120862942088297489436139518430272410730916110934 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6_20_23 : part kit data 2 2 1 [6, 24] (win p22_6 20 3) 17538733272838045575017113418401902987455959973120 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6Join_10_23 : part kit data 2 2 1 [6, 24] (win p22_6 10 13) 21659596214926342983323614512780760736658563727190 = true :=
  splitPart (i:=10) (n:=10) (m:=3) block2221_6_10_20 block2221_6_20_23 (by decide +kernel)
theorem block2221_6Join_0_23 : part kit data 2 2 1 [6, 24] (win p22_6 0 23) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=10) (m:=13) block2221_6_0_10 block2221_6Join_10_23 (by decide +kernel)
theorem head2221_6 : [[6, 24]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_6) (n:=23) (by decide +kernel) block2221_6Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_6Unit : (win reps2 6 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 6 1 = [[6, 24]] by decide +kernel]
  exact head2221_6
theorem block2221_7_0_12 : part kit data 2 2 1 [6, 33] (win p22_7 0 12) 1066863071591718295829900073236121289471171350730 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_7_12_24 : part kit data 2 2 1 [6, 33] (win p22_7 12 12) 22317207727193127079427957773073334227762303348533 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_7Join_0_24 : part kit data 2 2 1 [6, 33] (win p22_7 0 24) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=12) block2221_7_0_12 block2221_7_12_24 (by decide +kernel)
theorem head2221_7 : [[6, 33]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_7) (n:=24) (by decide +kernel) block2221_7Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_7Unit : (win reps2 7 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 7 1 = [[6, 33]] by decide +kernel]
  exact head2221_7
theorem block2221_8_0_10 : part kit data 2 2 1 [6, 48] (win p22_8 0 10) 6147763925806176909012299533938711425823861854987 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_8_10_20 : part kit data 2 2 1 [6, 48] (win p22_8 10 10) 4077038568271972116205963895716938138298599125500 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_8_20_23 : part kit data 2 2 1 [6, 48] (win p22_8 20 3) 13159223727769797204200707306086273435331792751616 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_8Join_10_23 : part kit data 2 2 1 [6, 48] (win p22_8 10 13) 17236262296041769320406671192358478044938895687164 = true :=
  splitPart (i:=10) (n:=10) (m:=3) block2221_8_10_20 block2221_8_20_23 (by decide +kernel)
theorem block2221_8Join_0_23 : part kit data 2 2 1 [6, 48] (win p22_8 0 23) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=10) (m:=13) block2221_8_0_10 block2221_8Join_10_23 (by decide +kernel)
theorem head2221_8 : [[6, 48]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_8) (n:=23) (by decide +kernel) block2221_8Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_8Unit : (win reps2 8 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 8 1 = [[6, 48]] by decide +kernel]
  exact head2221_8
theorem block2221_9_0_11 : part kit data 2 2 1 [6, 192] (win p22_9 0 11) 9445664510618289109951173255723303105465323053505 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_9_11_23 : part kit data 2 2 1 [6, 192] (win p22_9 11 12) 11015001621869249334018640807178385398643670425598 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_9_23_25 : part kit data 2 2 1 [6, 192] (win p22_9 23 2) 17538376462616270443781990321380756482746361053264 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_9Join_11_25 : part kit data 2 2 1 [6, 192] (win p22_9 11 14) 22707371535161908104985891748109161710642638135294 = true :=
  splitPart (i:=11) (n:=12) (m:=2) block2221_9_11_23 block2221_9_23_25 (by decide +kernel)
theorem block2221_9Join_0_25 : part kit data 2 2 1 [6, 192] (win p22_9 0 25) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=11) (m:=14) block2221_9_0_11 block2221_9Join_11_25 (by decide +kernel)
theorem head2221_9 : [[6, 192]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_9) (n:=25) (by decide +kernel) block2221_9Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_9Unit : (win reps2 9 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 9 1 = [[6, 192]] by decide +kernel]
  exact head2221_9

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_10_0_11 : part kit data 2 2 1 [10, 20] (win p22_10 0 11) 723187118347951122149184540950802429338912374819 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_10_11_22 : part kit data 2 2 1 [10, 20] (win p22_10 11 11) 22661569428351747447059593298476001290813581557758 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_10Join_0_22 : part kit data 2 2 1 [10, 20] (win p22_10 0 22) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=11) (m:=11) block2221_10_0_11 block2221_10_11_22 (by decide +kernel)
theorem head2221_10 : [[10, 20]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_10) (n:=22) (by decide +kernel) block2221_10Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_10Unit : (win reps2 10 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 10 1 = [[10, 20]] by decide +kernel]
  exact head2221_10
theorem block2221_11_0_11 : part kit data 2 2 1 [10, 33] (win p22_11 0 11) 7232564876818474212144102091791847453983497626785 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_11_11_22 : part kit data 2 2 1 [10, 33] (win p22_11 11 11) 16151461344976305493571087199687996041557716237150 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_11Join_0_22 : part kit data 2 2 1 [10, 33] (win p22_11 0 22) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=11) (m:=11) block2221_11_0_11 block2221_11_11_22 (by decide +kernel)
theorem head2221_11 : [[10, 33]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_11) (n:=22) (by decide +kernel) block2221_11Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_11Unit : (win reps2 11 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 11 1 = [[10, 33]] by decide +kernel]
  exact head2221_11
theorem block2221_12_0_11 : part kit data 2 2 1 [10, 36] (win p22_12 0 11) 540866593471470507209918266619302261722669898476 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_12_11_21 : part kit data 2 2 1 [10, 36] (win p22_12 11 10) 22889545850739898091664218844730215366965104228319 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_12Join_0_21 : part kit data 2 2 1 [10, 36] (win p22_12 0 21) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=11) (m:=10) block2221_12_0_11 block2221_12_11_21 (by decide +kernel)
theorem head2221_12 : [[10, 36]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_12) (n:=21) (by decide +kernel) block2221_12Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_12Unit : (win reps2 12 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 12 1 = [[10, 36]] by decide +kernel]
  exact head2221_12
theorem block2221_13_0_11 : part kit data 2 2 1 [10, 65] (win p22_13 0 11) 843389393685706579777517607870541300244185911632 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_13_11_22 : part kit data 2 2 1 [10, 65] (win p22_13 11 11) 23271387723013722915764621131114263246091214384879 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_13Join_0_22 : part kit data 2 2 1 [10, 65] (win p22_13 0 22) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=11) (m:=11) block2221_13_0_11 block2221_13_11_22 (by decide +kernel)
theorem head2221_13 : [[10, 65]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_13) (n:=22) (by decide +kernel) block2221_13Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_13Unit : (win reps2 13 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 13 1 = [[10, 65]] by decide +kernel]
  exact head2221_13
theorem block2221_14_0_11 : part kit data 2 2 1 [10, 68] (win p22_14 0 11) 1988782446864468813740685738170738611639025776936 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_14_11_23 : part kit data 2 2 1 [10, 68] (win p22_14 11 12) 7145961166057759454289410190438242648571883747327 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_14_23_24 : part kit data 2 2 1 [10, 68] (win p22_14 23 1) 14615373185572529577302919643100799818059242816520 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_14Join_11_24 : part kit data 2 2 1 [10, 68] (win p22_14 11 13) 21760977539707071003247196981064465757232556865535 = true :=
  splitPart (i:=11) (n:=12) (m:=1) block2221_14_11_23 block2221_14_23_24 (by decide +kernel)
theorem block2221_14Join_0_24 : part kit data 2 2 1 [10, 68] (win p22_14 0 24) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=11) (m:=13) block2221_14_0_11 block2221_14Join_11_24 (by decide +kernel)
theorem head2221_14 : [[10, 68]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_14) (n:=24) (by decide +kernel) block2221_14Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_14Unit : (win reps2 14 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 14 1 = [[10, 68]] by decide +kernel]
  exact head2221_14

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_15_0_13 : part kit data 2 2 1 [10, 192] (win p22_15 0 13) 4512226721507936076201368703737189869755872274753 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_15_13_24 : part kit data 2 2 1 [10, 192] (win p22_15 13 11) 23256304388125485858719067203003412325514598012606 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_15Join_0_24 : part kit data 2 2 1 [10, 192] (win p22_15 0 24) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=13) (m:=11) block2221_15_0_13 block2221_15_13_24 (by decide +kernel)
theorem head2221_15 : [[10, 192]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_15) (n:=24) (by decide +kernel) block2221_15Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_15Unit : (win reps2 15 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 15 1 = [[10, 192]] by decide +kernel]
  exact head2221_15
theorem block2221_16_0_12 : part kit data 2 2 1 [10, 257] (win p22_16 0 12) 5609094493169550987280528686494943799366536378287 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_16_12_22 : part kit data 2 2 1 [10, 257] (win p22_16 12 10) 19247853413693637901623549678912731874658527598832 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_16Join_0_22 : part kit data 2 2 1 [10, 257] (win p22_16 0 22) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=10) block2221_16_0_12 block2221_16_12_22 (by decide +kernel)
theorem head2221_16 : [[10, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_16) (n:=22) (by decide +kernel) block2221_16Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_16Unit : (win reps2 16 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 16 1 = [[10, 257]] by decide +kernel]
  exact head2221_16
theorem block2221_17_0_11 : part kit data 2 2 1 [10, 288] (win p22_17 0 11) 1478870352562860335167956994040435549772310756404 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_17_11_22 : part kit data 2 2 1 [10, 288] (win p22_17 11 11) 7249463004737241444537343117444195604354805231563 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_17_22_24 : part kit data 2 2 1 [10, 288] (win p22_17 22 2) 14661401923321973202694904085631941557872671391776 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_17Join_11_24 : part kit data 2 2 1 [10, 288] (win p22_17 11 13) 21910864928059214647227295367361059787250771914731 = true :=
  splitPart (i:=11) (n:=11) (m:=2) block2221_17_11_22 block2221_17_22_24 (by decide +kernel)
theorem block2221_17Join_0_24 : part kit data 2 2 1 [10, 288] (win p22_17 0 24) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=11) (m:=13) block2221_17_0_11 block2221_17Join_11_24 (by decide +kernel)
theorem head2221_17 : [[10, 288]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_17) (n:=24) (by decide +kernel) block2221_17Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_17Unit : (win reps2 17 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 17 1 = [[10, 288]] by decide +kernel]
  exact head2221_17
theorem block2221_18_0_11 : part kit data 2 2 1 [33, 68] (win p22_18 0 11) 1957100755382821566130514583511074319646036064959 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_18_11_22 : part kit data 2 2 1 [33, 68] (win p22_18 11 11) 21237447856507498243261309691510347562421404972904 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_18_22_26 : part kit data 2 2 1 [33, 68] (win p22_18 22 4) 11881492077847926433735083699040808265258731832480 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_18Join_11_26 : part kit data 2 2 1 [33, 68] (win p22_18 11 15) 21426926138809913715025663357130052226361897400296 = true :=
  splitPart (i:=11) (n:=11) (m:=4) block2221_18_11_22 block2221_18_22_26 (by decide +kernel)
theorem block2221_18Join_0_26 : part kit data 2 2 1 [33, 68] (win p22_18 0 26) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=11) (m:=15) block2221_18_0_11 block2221_18Join_11_26 (by decide +kernel)
theorem head2221_18 : [[33, 68]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_18) (n:=26) (by decide +kernel) block2221_18Join_0_26) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_18Unit : (win reps2 18 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 18 1 = [[33, 68]] by decide +kernel]
  exact head2221_18
theorem block2221_19_0_11 : part kit data 2 2 1 [33, 72] (win p22_19 0 11) 3893966482900518542813966172102599446771172790385 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_19_11_24 : part kit data 2 2 1 [33, 72] (win p22_19 11 13) 19490461127807504620645591537920547160687670439886 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_19Join_0_24 : part kit data 2 2 1 [33, 72] (win p22_19 0 24) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=11) (m:=13) block2221_19_0_11 block2221_19_11_24 (by decide +kernel)
theorem head2221_19 : [[33, 72]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_19) (n:=24) (by decide +kernel) block2221_19Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_19Unit : (win reps2 19 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 19 1 = [[33, 72]] by decide +kernel]
  exact head2221_19

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_20_0_12 : part kit data 2 2 1 [33, 192] (win p22_20 0 12) 9320154358783889023327807456152125242015489813422 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_20_12_24 : part kit data 2 2 1 [33, 192] (win p22_20 12 12) 16986206003705131880146371177803416663789277255163 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_20_24_25 : part kit data 2 2 1 [33, 192] (win p22_20 24 1) 713710958641832368070769426426578523450769408 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_20Join_12_25 : part kit data 2 2 1 [33, 192] (win p22_20 12 13) 16986919714663771116366012528700301454867170301435 = true :=
  splitPart (i:=12) (n:=12) (m:=1) block2221_20_12_24 block2221_20_24_25 (by decide +kernel)
theorem block2221_20Join_0_25 : part kit data 2 2 1 [33, 192] (win p22_20 0 25) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=13) block2221_20_0_12 block2221_20Join_12_25 (by decide +kernel)
theorem head2221_20 : [[33, 192]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_20) (n:=25) (by decide +kernel) block2221_20Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_20Unit : (win reps2 20 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 20 1 = [[33, 192]] by decide +kernel]
  exact head2221_20
theorem block2221_21_0_12 : part kit data 2 2 1 [33, 258] (win p22_21 0 12) 472242409567937236499971116349274382306247299186 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_21_12_24 : part kit data 2 2 1 [33, 258] (win p22_21 12 12) 22912854223496054501738851194547232749382066384781 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_21Join_0_24 : part kit data 2 2 1 [33, 258] (win p22_21 0 24) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=12) block2221_21_0_12 block2221_21_12_24 (by decide +kernel)
theorem head2221_21 : [[33, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_21) (n:=24) (by decide +kernel) block2221_21Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_21Unit : (win reps2 21 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 21 1 = [[33, 258]] by decide +kernel]
  exact head2221_21
theorem block2221_22_0_12 : part kit data 2 2 1 [36, 72] (win p22_22 0 12) 4719179709759192237085816694185887834890589436537 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_22_12_24 : part kit data 2 2 1 [36, 72] (win p22_22 12 12) 21816633107535257538225261164719956638418436114431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_22Join_0_24 : part kit data 2 2 1 [36, 72] (win p22_22 0 24) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=12) block2221_22_0_12 block2221_22_12_24 (by decide +kernel)
theorem head2221_22 : [[36, 72]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_22) (n:=24) (by decide +kernel) block2221_22Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_22Unit : (win reps2 22 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 22 1 = [[36, 72]] by decide +kernel]
  exact head2221_22
theorem block2221_23_0_12 : part kit data 2 2 1 [36, 130] (win p22_23 0 12) 2942089091695472613193621040334791212514914484260 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_23_12_23 : part kit data 2 2 1 [36, 130] (win p22_23 12 11) 20441981708450999067493947346911665472756927938555 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_23Join_0_23 : part kit data 2 2 1 [36, 130] (win p22_23 0 23) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=11) block2221_23_0_12 block2221_23_12_23 (by decide +kernel)
theorem head2221_23 : [[36, 130]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_23) (n:=23) (by decide +kernel) block2221_23Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_23Unit : (win reps2 23 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 23 1 = [[36, 130]] by decide +kernel]
  exact head2221_23
theorem block2221_24_0_11 : part kit data 2 2 1 [36, 192] (win p22_24 0 11) 2299576967816764715264021085109446713752240049965 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_24_11_24 : part kit data 2 2 1 [36, 192] (win p22_24 11 13) 10625221325751495370533998894880643219699336590335 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_24_24_25 : part kit data 2 2 1 [36, 192] (win p22_24 24 1) 11920729541404350337565907758203455087353296224264 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_24Join_11_25 : part kit data 2 2 1 [36, 192] (win p22_24 11 14) 22545950867155181094102014119285411394894402925567 = true :=
  splitPart (i:=11) (n:=13) (m:=1) block2221_24_11_24 block2221_24_24_25 (by decide +kernel)
theorem block2221_24Join_0_25 : part kit data 2 2 1 [36, 192] (win p22_24 0 25) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=11) (m:=14) block2221_24_0_11 block2221_24Join_11_25 (by decide +kernel)
theorem head2221_24 : [[36, 192]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_24) (n:=25) (by decide +kernel) block2221_24Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_24Unit : (win reps2 24 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 24 1 = [[36, 192]] by decide +kernel]
  exact head2221_24

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_25_0_10 : part kit data 2 2 1 [36, 258] (win p22_25 0 10) 2070627885363208636965423208445117327952084831191 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_25_10_21 : part kit data 2 2 1 [36, 258] (win p22_25 10 11) 9624596173512665511344885676648257217272325494792 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_25_21_25 : part kit data 2 2 1 [36, 258] (win p22_25 21 4) 11693440694792149515423753934453601560438776603880 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_25Join_10_25 : part kit data 2 2 1 [36, 258] (win p22_25 10 15) 21316609620609035186582509496331203498909864262888 = true :=
  splitPart (i:=10) (n:=11) (m:=4) block2221_25_10_21 block2221_25_21_25 (by decide +kernel)
theorem block2221_25Join_0_25 : part kit data 2 2 1 [36, 258] (win p22_25 0 25) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=10) (m:=15) block2221_25_0_10 block2221_25Join_10_25 (by decide +kernel)
theorem head2221_25 : [[36, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_25) (n:=25) (by decide +kernel) block2221_25Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_25Unit : (win reps2 25 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 25 1 = [[36, 258]] by decide +kernel]
  exact head2221_25
theorem block2221_26_0_12 : part kit data 2 2 1 [36, 264] (win p22_26 0 12) 3512177624513361417182531284857481328934588640828 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_26_12_23 : part kit data 2 2 1 [36, 264] (win p22_26 12 11) 19871854888429458387710038615663576362214799840239 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_26Join_0_23 : part kit data 2 2 1 [36, 264] (win p22_26 0 23) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=11) block2221_26_0_12 block2221_26_12_23 (by decide +kernel)
theorem head2221_26 : [[36, 264]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_26) (n:=23) (by decide +kernel) block2221_26Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_26Unit : (win reps2 26 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 26 1 = [[36, 264]] by decide +kernel]
  exact head2221_26
theorem block2221_27_0_12 : part kit data 2 2 1 [192, 288] (win p22_27 0 12) 21085519937139166379103354888934517727679439953917 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_27_12_25 : part kit data 2 2 1 [192, 288] (win p22_27 12 13) 13991232982989803541437071985711206151169859954478 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_27_25_26 : part kit data 2 2 1 [192, 288] (win p22_27 25 1) 11692024597468966425449927441277560160570675823652 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_27Join_12_26 : part kit data 2 2 1 [192, 288] (win p22_27 12 14) 13991232982989803628904963401459034854442381125422 = true :=
  splitPart (i:=12) (n:=13) (m:=1) block2221_27_12_25 block2221_27_25_26 (by decide +kernel)
theorem block2221_27Join_0_26 : part kit data 2 2 1 [192, 288] (win p22_27 0 26) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=14) block2221_27_0_12 block2221_27Join_12_26 (by decide +kernel)
theorem head2221_27 : [[192, 288]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_27) (n:=26) (by decide +kernel) block2221_27Join_0_26) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_27Unit : (win reps2 27 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 27 1 = [[192, 288]] by decide +kernel]
  exact head2221_27

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book2221Join_1_3 : (win reps2 1 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head2221_1Unit head2221_2Unit
theorem book2221Join_0_3 : (win reps2 0 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head2221_0Unit book2221Join_1_3
theorem book2221Join_3_5 : (win reps2 3 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=3) (n:=1) (m:=1) head2221_3Unit head2221_4Unit
theorem book2221Join_5_7 : (win reps2 5 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=5) (n:=1) (m:=1) head2221_5Unit head2221_6Unit
theorem book2221Join_3_7 : (win reps2 3 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=3) (n:=2) (m:=2) book2221Join_3_5 book2221Join_5_7
theorem book2221Join_0_7 : (win reps2 0 7).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=3) (m:=4) book2221Join_0_3 book2221Join_3_7
theorem book2221Join_8_10 : (win reps2 8 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=8) (n:=1) (m:=1) head2221_8Unit head2221_9Unit
theorem book2221Join_7_10 : (win reps2 7 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=7) (n:=1) (m:=2) head2221_7Unit book2221Join_8_10
theorem book2221Join_10_12 : (win reps2 10 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=10) (n:=1) (m:=1) head2221_10Unit head2221_11Unit
theorem book2221Join_12_14 : (win reps2 12 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=12) (n:=1) (m:=1) head2221_12Unit head2221_13Unit
theorem book2221Join_10_14 : (win reps2 10 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=10) (n:=2) (m:=2) book2221Join_10_12 book2221Join_12_14
theorem book2221Join_7_14 : (win reps2 7 7).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=7) (n:=3) (m:=4) book2221Join_7_10 book2221Join_10_14
theorem book2221Join_0_14 : (win reps2 0 14).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=7) (m:=7) book2221Join_0_7 book2221Join_7_14
theorem book2221Join_15_17 : (win reps2 15 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=15) (n:=1) (m:=1) head2221_15Unit head2221_16Unit
theorem book2221Join_14_17 : (win reps2 14 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=14) (n:=1) (m:=2) head2221_14Unit book2221Join_15_17
theorem book2221Join_17_19 : (win reps2 17 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=17) (n:=1) (m:=1) head2221_17Unit head2221_18Unit
theorem book2221Join_19_21 : (win reps2 19 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=19) (n:=1) (m:=1) head2221_19Unit head2221_20Unit
theorem book2221Join_17_21 : (win reps2 17 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=17) (n:=2) (m:=2) book2221Join_17_19 book2221Join_19_21
theorem book2221Join_14_21 : (win reps2 14 7).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=14) (n:=3) (m:=4) book2221Join_14_17 book2221Join_17_21
theorem book2221Join_22_24 : (win reps2 22 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=22) (n:=1) (m:=1) head2221_22Unit head2221_23Unit
theorem book2221Join_21_24 : (win reps2 21 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=21) (n:=1) (m:=2) head2221_21Unit book2221Join_22_24
theorem book2221Join_24_26 : (win reps2 24 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=24) (n:=1) (m:=1) head2221_24Unit head2221_25Unit
theorem book2221Join_26_28 : (win reps2 26 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=26) (n:=1) (m:=1) head2221_26Unit head2221_27Unit
theorem book2221Join_24_28 : (win reps2 24 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=24) (n:=2) (m:=2) book2221Join_24_26 book2221Join_26_28
theorem book2221Join_21_28 : (win reps2 21 7).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=21) (n:=3) (m:=4) book2221Join_21_24 book2221Join_24_28
theorem book2221Join_14_28 : (win reps2 14 14).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=14) (n:=7) (m:=7) book2221Join_14_21 book2221Join_21_28
theorem book2221Join_0_28 : (win reps2 0 28).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=14) (m:=14) book2221Join_0_14 book2221Join_14_28
theorem book2221 : (kit.heads 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  endAll (xs:=reps2) (n:=28) (by decide +kernel) book2221Join_0_28

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem allBook : Book kit data bundle :=
  dispatch kit data bundle book4300 book4210 book4111 book3310 book3220 book3211 book2221
theorem allPending : kit.Pending bundle := pending kit data bundle allFacts allBook

end EFL13M33Three.QuadNine.OddFour.Tables.Y5
namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open OddThree.OrbitRows
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem cellInput : OddFour.CellsOK kit := OddFour.Cells.Y5.asCells (K:=kit) (by decide +kernel)
theorem assembled : ∃ K : Slim.Kit roots, OddFour.CellsOK K ∧ K.Checked := by
  refine ⟨kit,cellInput,?_⟩
  intro a b c d hs q hq
  exact ⟨kit.lookup bundle a b q, allPending a b c d hs q hq⟩
end EFL13M33Three.QuadNine.OddFour.Tables.Y5
