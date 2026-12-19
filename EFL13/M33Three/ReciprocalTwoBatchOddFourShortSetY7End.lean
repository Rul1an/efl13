module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY7G2
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY7G11
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY7G28
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY7G16
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY7G18
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY7G22
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY7End
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_24_0_13 : part kit data 2 2 1 [33, 136] (win p22_24 0 13) 1088627553421631260813734932699192174991833006079 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_24_13_21 : part kit data 2 2 1 [33, 136] (win p22_24 13 8) 372942467149438995251164896495071297367985259770 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_24Join_0_21 : part kit data 2 2 1 [33, 136] (win p22_24 0 21) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=13) (m:=8) block2221_24_0_13 block2221_24_13_21 (by decide +kernel)
theorem head2221_24 : [[33, 136]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_24) (n:=21) (by decide +kernel) block2221_24Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_24Unit : (win reps2 24 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 24 1 = [[33, 136]] by decide +kernel]
  exact head2221_24
theorem block2221_25_0_12 : part kit data 2 2 1 [33, 258] (win p22_25 0 12) 1336650097551700250193041939790026860443715759167 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_25_12_25 : part kit data 2 2 1 [33, 258] (win p22_25 12 13) 490226949111931339194386726060843464821846217719 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_25Join_0_25 : part kit data 2 2 1 [33, 258] (win p22_25 0 25) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=12) (m:=13) block2221_25_0_12 block2221_25_12_25 (by decide +kernel)
theorem head2221_25 : [[33, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_25) (n:=25) (by decide +kernel) block2221_25Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_25Unit : (win reps2 25 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 25 1 = [[33, 258]] by decide +kernel]
  exact head2221_25
theorem block2221_26_0_13 : part kit data 2 2 1 [33, 260] (win p22_26 0 13) 1418360148726997227224458741599148807213888767991 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_26_13_22 : part kit data 2 2 1 [33, 260] (win p22_26 13 9) 773914956463747275539125938711405186941249453566 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_26Join_0_22 : part kit data 2 2 1 [33, 260] (win p22_26 0 22) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=13) (m:=9) block2221_26_0_13 block2221_26_13_22 (by decide +kernel)
theorem head2221_26 : [[33, 260]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_26) (n:=22) (by decide +kernel) block2221_26Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_26Unit : (win reps2 26 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 26 1 = [[33, 260]] by decide +kernel]
  exact head2221_26
theorem block2221_27_0_13 : part kit data 2 2 1 [33, 384] (win p22_27 0 13) 703071569652262585730679573651333551103614917631 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_27_13_23 : part kit data 2 2 1 [33, 384] (win p22_27 13 10) 764183660036905667217967513899586377238218532350 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_27Join_0_23 : part kit data 2 2 1 [33, 384] (win p22_27 0 23) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=13) (m:=10) block2221_27_0_13 block2221_27_13_23 (by decide +kernel)
theorem head2221_27 : [[33, 384]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_27) (n:=23) (by decide +kernel) block2221_27Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_27Unit : (win reps2 27 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 27 1 = [[33, 384]] by decide +kernel]
  exact head2221_27
theorem block2221_28_0_14 : part kit data 2 2 1 [36, 72] (win p22_28 0 14) 723210379193930680550242434296484390089395269631 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_28_14_21 : part kit data 2 2 1 [36, 72] (win p22_28 14 7) 818525158983103281147427616607886190960065926654 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_28Join_0_21 : part kit data 2 2 1 [36, 72] (win p22_28 0 21) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=14) (m:=7) block2221_28_0_14 block2221_28_14_21 (by decide +kernel)
theorem head2221_28 : [[36, 72]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_28) (n:=21) (by decide +kernel) block2221_28Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_28Unit : (win reps2 28 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 28 1 = [[36, 72]] by decide +kernel]
  exact head2221_28
theorem block2221_29_0_12 : part kit data 2 2 1 [36, 136] (win p22_29 0 12) 1395329031730428434062483077991551433631395158783 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_29_12_18 : part kit data 2 2 1 [36, 136] (win p22_29 12 6) 981049616939972526567851370089656810604776187390 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_29Join_0_18 : part kit data 2 2 1 [36, 136] (win p22_29 0 18) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=12) (m:=6) block2221_29_0_12 block2221_29_12_18 (by decide +kernel)
theorem head2221_29 : [[36, 136]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_29) (n:=18) (by decide +kernel) block2221_29Join_0_18) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_29Unit : (win reps2 29 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 29 1 = [[36, 136]] by decide +kernel]
  exact head2221_29
theorem block2221_30_0_12 : part kit data 2 2 1 [36, 384] (win p22_30 0 12) 596087143973191233273659567945349563814355205086 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_30_12_23 : part kit data 2 2 1 [36, 384] (win p22_30 12 11) 865597800331804958059030236583333226114577548799 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_30Join_0_23 : part kit data 2 2 1 [36, 384] (win p22_30 0 23) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=12) (m:=11) block2221_30_0_12 block2221_30_12_23 (by decide +kernel)
theorem head2221_30 : [[36, 384]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_30) (n:=23) (by decide +kernel) block2221_30Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_30Unit : (win reps2 30 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 30 1 = [[36, 384]] by decide +kernel]
  exact head2221_30
theorem block2221_31_0_13 : part kit data 2 2 1 [96, 384] (win p22_31 0 13) 647602140864948861495324761255904411208753363967 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_31_13_21 : part kit data 2 2 1 [96, 384] (win p22_31 13 8) 820656655023920556816226975869846420816803906814 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_31Join_0_21 : part kit data 2 2 1 [96, 384] (win p22_31 0 21) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=13) (m:=8) block2221_31_0_13 block2221_31_13_21 (by decide +kernel)
theorem head2221_31 : [[96, 384]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_31) (n:=21) (by decide +kernel) block2221_31Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_31Unit : (win reps2 31 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 31 1 = [[96, 384]] by decide +kernel]
  exact head2221_31

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book2221Join_0_2 : (win reps2 0 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=1) (m:=1) head2221_0Unit head2221_1Unit
theorem book2221Join_2_4 : (win reps2 2 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=2) (n:=1) (m:=1) head2221_2Unit head2221_3Unit
theorem book2221Join_0_4 : (win reps2 0 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=2) (m:=2) book2221Join_0_2 book2221Join_2_4
theorem book2221Join_4_6 : (win reps2 4 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=4) (n:=1) (m:=1) head2221_4Unit head2221_5Unit
theorem book2221Join_6_8 : (win reps2 6 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=6) (n:=1) (m:=1) head2221_6Unit head2221_7Unit
theorem book2221Join_4_8 : (win reps2 4 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=4) (n:=2) (m:=2) book2221Join_4_6 book2221Join_6_8
theorem book2221Join_0_8 : (win reps2 0 8).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=4) (m:=4) book2221Join_0_4 book2221Join_4_8
theorem book2221Join_8_10 : (win reps2 8 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=8) (n:=1) (m:=1) head2221_8Unit head2221_9Unit
theorem book2221Join_10_12 : (win reps2 10 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=10) (n:=1) (m:=1) head2221_10Unit head2221_11Unit
theorem book2221Join_8_12 : (win reps2 8 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=8) (n:=2) (m:=2) book2221Join_8_10 book2221Join_10_12
theorem book2221Join_12_14 : (win reps2 12 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=12) (n:=1) (m:=1) head2221_12Unit head2221_13Unit
theorem book2221Join_14_16 : (win reps2 14 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=14) (n:=1) (m:=1) head2221_14Unit head2221_15Unit
theorem book2221Join_12_16 : (win reps2 12 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=12) (n:=2) (m:=2) book2221Join_12_14 book2221Join_14_16
theorem book2221Join_8_16 : (win reps2 8 8).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=8) (n:=4) (m:=4) book2221Join_8_12 book2221Join_12_16
theorem book2221Join_0_16 : (win reps2 0 16).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=8) (m:=8) book2221Join_0_8 book2221Join_8_16
theorem book2221Join_16_18 : (win reps2 16 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=16) (n:=1) (m:=1) head2221_16Unit head2221_17Unit
theorem book2221Join_18_20 : (win reps2 18 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=18) (n:=1) (m:=1) head2221_18Unit head2221_19Unit
theorem book2221Join_16_20 : (win reps2 16 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=16) (n:=2) (m:=2) book2221Join_16_18 book2221Join_18_20
theorem book2221Join_20_22 : (win reps2 20 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=20) (n:=1) (m:=1) head2221_20Unit head2221_21Unit
theorem book2221Join_22_24 : (win reps2 22 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=22) (n:=1) (m:=1) head2221_22Unit head2221_23Unit
theorem book2221Join_20_24 : (win reps2 20 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=20) (n:=2) (m:=2) book2221Join_20_22 book2221Join_22_24
theorem book2221Join_16_24 : (win reps2 16 8).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=16) (n:=4) (m:=4) book2221Join_16_20 book2221Join_20_24
theorem book2221Join_24_26 : (win reps2 24 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=24) (n:=1) (m:=1) head2221_24Unit head2221_25Unit
theorem book2221Join_26_28 : (win reps2 26 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=26) (n:=1) (m:=1) head2221_26Unit head2221_27Unit
theorem book2221Join_24_28 : (win reps2 24 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=24) (n:=2) (m:=2) book2221Join_24_26 book2221Join_26_28
theorem book2221Join_28_30 : (win reps2 28 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=28) (n:=1) (m:=1) head2221_28Unit head2221_29Unit
theorem book2221Join_30_32 : (win reps2 30 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=30) (n:=1) (m:=1) head2221_30Unit head2221_31Unit
theorem book2221Join_28_32 : (win reps2 28 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=28) (n:=2) (m:=2) book2221Join_28_30 book2221Join_30_32
theorem book2221Join_24_32 : (win reps2 24 8).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=24) (n:=4) (m:=4) book2221Join_24_28 book2221Join_28_32
theorem book2221Join_16_32 : (win reps2 16 16).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=16) (n:=8) (m:=8) book2221Join_16_24 book2221Join_24_32
theorem book2221Join_0_32 : (win reps2 0 32).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=16) (m:=16) book2221Join_0_16 book2221Join_16_32
theorem book2221 : (kit.heads 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  endAll (xs:=reps2) (n:=32) (by decide +kernel) book2221Join_0_32

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem allBook : Book kit data bundle :=
  dispatch kit data bundle book4300 book4210 book4111 book3310 book3220 book3211 book2221
theorem allPending : kit.Pending bundle := pending kit data bundle allFacts allBook

end EFL13M33Three.QuadNine.OddFour.Tables.Y7
namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open OddThree.OrbitRows
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem cellInput : OddFour.CellsOK kit := OddFour.Cells.Y7.asCells (K:=kit) (by decide +kernel)
theorem assembled : ∃ K : Slim.Kit roots, OddFour.CellsOK K ∧ K.Checked := by
  refine ⟨kit,cellInput,?_⟩
  intro a b c d hs q hq
  exact ⟨kit.lookup bundle a b q, allPending a b c d hs q hq⟩
end EFL13M33Three.QuadNine.OddFour.Tables.Y7
