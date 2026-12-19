module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY7G2
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY7G11
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section
set_option Elab.async false

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4300_24_0_10 : part kit data 3 0 0 [33, 72, 130, 260] (win p43_24 0 10) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_24 : [[33, 72, 130, 260]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_24) (n:=10) (by decide +kernel) block4300_24_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_24Unit : (win reps4 24 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 24 1 = [[33, 72, 130, 260]] by decide +kernel]
  exact head4300_24

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book4300Join_1_3 : (win reps4 1 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head4300_1Unit head4300_2Unit
theorem book4300Join_0_3 : (win reps4 0 3).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head4300_0Unit book4300Join_1_3
theorem book4300Join_4_6 : (win reps4 4 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=4) (n:=1) (m:=1) head4300_4Unit head4300_5Unit
theorem book4300Join_3_6 : (win reps4 3 3).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=3) (n:=1) (m:=2) head4300_3Unit book4300Join_4_6
theorem book4300Join_0_6 : (win reps4 0 6).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=0) (n:=3) (m:=3) book4300Join_0_3 book4300Join_3_6
theorem book4300Join_7_9 : (win reps4 7 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=7) (n:=1) (m:=1) head4300_7Unit head4300_8Unit
theorem book4300Join_6_9 : (win reps4 6 3).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=6) (n:=1) (m:=2) head4300_6Unit book4300Join_7_9
theorem book4300Join_10_12 : (win reps4 10 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=10) (n:=1) (m:=1) head4300_10Unit head4300_11Unit
theorem book4300Join_9_12 : (win reps4 9 3).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=9) (n:=1) (m:=2) head4300_9Unit book4300Join_10_12
theorem book4300Join_6_12 : (win reps4 6 6).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=6) (n:=3) (m:=3) book4300Join_6_9 book4300Join_9_12
theorem book4300Join_0_12 : (win reps4 0 12).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=0) (n:=6) (m:=6) book4300Join_0_6 book4300Join_6_12
theorem book4300Join_13_15 : (win reps4 13 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=13) (n:=1) (m:=1) head4300_13Unit head4300_14Unit
theorem book4300Join_12_15 : (win reps4 12 3).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=12) (n:=1) (m:=2) head4300_12Unit book4300Join_13_15
theorem book4300Join_16_18 : (win reps4 16 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=16) (n:=1) (m:=1) head4300_16Unit head4300_17Unit
theorem book4300Join_15_18 : (win reps4 15 3).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=15) (n:=1) (m:=2) head4300_15Unit book4300Join_16_18
theorem book4300Join_12_18 : (win reps4 12 6).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=12) (n:=3) (m:=3) book4300Join_12_15 book4300Join_15_18
theorem book4300Join_19_21 : (win reps4 19 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=19) (n:=1) (m:=1) head4300_19Unit head4300_20Unit
theorem book4300Join_18_21 : (win reps4 18 3).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=18) (n:=1) (m:=2) head4300_18Unit book4300Join_19_21
theorem book4300Join_21_23 : (win reps4 21 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=21) (n:=1) (m:=1) head4300_21Unit head4300_22Unit
theorem book4300Join_23_25 : (win reps4 23 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=23) (n:=1) (m:=1) head4300_23Unit head4300_24Unit
theorem book4300Join_21_25 : (win reps4 21 4).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=21) (n:=2) (m:=2) book4300Join_21_23 book4300Join_23_25
theorem book4300Join_18_25 : (win reps4 18 7).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=18) (n:=3) (m:=4) book4300Join_18_21 book4300Join_21_25
theorem book4300Join_12_25 : (win reps4 12 13).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=12) (n:=6) (m:=7) book4300Join_12_18 book4300Join_18_25
theorem book4300Join_0_25 : (win reps4 0 25).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=0) (n:=12) (m:=13) book4300Join_0_12 book4300Join_12_25
theorem book4300 : (kit.heads 4).all (rowCheck kit data bundle 4 3 0 0) = true :=
  endAll (xs:=reps4) (n:=25) (by decide +kernel) book4300Join_0_25

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4210_0_0_8 : part kit data 2 1 0 [3, 12, 96, 384] (win p42_0 0 8) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_0 : [[3, 12, 96, 384]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_0) (n:=8) (by decide +kernel) block4210_0_0_8) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_0Unit : (win reps4 0 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 0 1 = [[3, 12, 96, 384]] by decide +kernel]
  exact head4210_0
theorem block4210_1_0_9 : part kit data 2 1 0 [3, 20, 72, 384] (win p42_1 0 9) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_1 : [[3, 20, 72, 384]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_1) (n:=9) (by decide +kernel) block4210_1_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_1Unit : (win reps4 1 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 1 1 = [[3, 20, 72, 384]] by decide +kernel]
  exact head4210_1
theorem block4210_2_0_10 : part kit data 2 1 0 [3, 20, 96, 384] (win p42_2 0 10) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_2 : [[3, 20, 96, 384]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_2) (n:=10) (by decide +kernel) block4210_2_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_2Unit : (win reps4 2 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 2 1 = [[3, 20, 96, 384]] by decide +kernel]
  exact head4210_2
theorem block4210_3_0_11 : part kit data 2 1 0 [3, 36, 72, 384] (win p42_3 0 11) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_3 : [[3, 36, 72, 384]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_3) (n:=11) (by decide +kernel) block4210_3_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_3Unit : (win reps4 3 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 3 1 = [[3, 36, 72, 384]] by decide +kernel]
  exact head4210_3
theorem block4210_4_0_12 : part kit data 2 1 0 [5, 10, 96, 384] (win p42_4 0 12) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_4 : [[5, 10, 96, 384]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_4) (n:=12) (by decide +kernel) block4210_4_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_4Unit : (win reps4 4 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 4 1 = [[5, 10, 96, 384]] by decide +kernel]
  exact head4210_4
theorem block4210_5_0_10 : part kit data 2 1 0 [5, 18, 72, 384] (win p42_5 0 10) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_5 : [[5, 18, 72, 384]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_5) (n:=10) (by decide +kernel) block4210_5_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_5Unit : (win reps4 5 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 5 1 = [[5, 18, 72, 384]] by decide +kernel]
  exact head4210_5
theorem block4210_6_0_10 : part kit data 2 1 0 [5, 18, 96, 384] (win p42_6 0 10) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_6 : [[5, 18, 96, 384]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_6) (n:=10) (by decide +kernel) block4210_6_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_6Unit : (win reps4 6 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 6 1 = [[5, 18, 96, 384]] by decide +kernel]
  exact head4210_6
theorem block4210_7_0_9 : part kit data 2 1 0 [5, 24, 34, 384] (win p42_7 0 9) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_7 : [[5, 24, 34, 384]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_7) (n:=9) (by decide +kernel) block4210_7_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_7Unit : (win reps4 7 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 7 1 = [[5, 24, 34, 384]] by decide +kernel]
  exact head4210_7

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4210_8_0_13 : part kit data 2 1 0 [5, 24, 66, 384] (win p42_8 0 13) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_8 : [[5, 24, 66, 384]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_8) (n:=13) (by decide +kernel) block4210_8_0_13) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_8Unit : (win reps4 8 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 8 1 = [[5, 24, 66, 384]] by decide +kernel]
  exact head4210_8
theorem block4210_9_0_10 : part kit data 2 1 0 [5, 24, 96, 384] (win p42_9 0 10) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_9 : [[5, 24, 96, 384]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_9) (n:=10) (by decide +kernel) block4210_9_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_9Unit : (win reps4 9 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 9 1 = [[5, 24, 96, 384]] by decide +kernel]
  exact head4210_9
theorem block4210_10_0_8 : part kit data 2 1 0 [5, 34, 72, 384] (win p42_10 0 8) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_10 : [[5, 34, 72, 384]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_10) (n:=8) (by decide +kernel) block4210_10_0_8) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_10Unit : (win reps4 10 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 10 1 = [[5, 34, 72, 384]] by decide +kernel]
  exact head4210_10
theorem block4210_11_0_9 : part kit data 2 1 0 [12, 17, 34, 384] (win p42_11 0 9) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_11 : [[12, 17, 34, 384]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_11) (n:=9) (by decide +kernel) block4210_11_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_11Unit : (win reps4 11 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 11 1 = [[12, 17, 34, 384]] by decide +kernel]
  exact head4210_11
theorem block4210_12_0_8 : part kit data 2 1 0 [12, 17, 96, 384] (win p42_12 0 8) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_12 : [[12, 17, 96, 384]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_12) (n:=8) (by decide +kernel) block4210_12_0_8) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_12Unit : (win reps4 12 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 12 1 = [[12, 17, 96, 384]] by decide +kernel]
  exact head4210_12
theorem block4210_13_0_10 : part kit data 2 1 0 [12, 33, 66, 384] (win p42_13 0 10) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_13 : [[12, 33, 66, 384]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_13) (n:=10) (by decide +kernel) block4210_13_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_13Unit : (win reps4 13 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 13 1 = [[12, 33, 66, 384]] by decide +kernel]
  exact head4210_13
theorem block4210_14_0_12 : part kit data 2 1 0 [17, 34, 72, 260] (win p42_14 0 12) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_14 : [[17, 34, 72, 260]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_14) (n:=12) (by decide +kernel) block4210_14_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_14Unit : (win reps4 14 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 14 1 = [[17, 34, 72, 260]] by decide +kernel]
  exact head4210_14
theorem block4210_15_0_11 : part kit data 2 1 0 [17, 34, 72, 384] (win p42_15 0 11) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_15 : [[17, 34, 72, 384]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_15) (n:=11) (by decide +kernel) block4210_15_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_15Unit : (win reps4 15 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 15 1 = [[17, 34, 72, 384]] by decide +kernel]
  exact head4210_15

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4210_16_0_10 : part kit data 2 1 0 [17, 34, 136, 260] (win p42_16 0 10) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_16 : [[17, 34, 136, 260]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_16) (n:=10) (by decide +kernel) block4210_16_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_16Unit : (win reps4 16 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 16 1 = [[17, 34, 136, 260]] by decide +kernel]
  exact head4210_16
theorem block4210_17_0_9 : part kit data 2 1 0 [17, 36, 72, 384] (win p42_17 0 9) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_17 : [[17, 36, 72, 384]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_17) (n:=9) (by decide +kernel) block4210_17_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_17Unit : (win reps4 17 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 17 1 = [[17, 36, 72, 384]] by decide +kernel]
  exact head4210_17
theorem block4210_18_0_11 : part kit data 2 1 0 [20, 33, 66, 136] (win p42_18 0 11) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_18 : [[20, 33, 66, 136]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_18) (n:=11) (by decide +kernel) block4210_18_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_18Unit : (win reps4 18 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 18 1 = [[20, 33, 66, 136]] by decide +kernel]
  exact head4210_18
theorem block4210_19_0_10 : part kit data 2 1 0 [20, 33, 66, 384] (win p42_19 0 10) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_19 : [[20, 33, 66, 384]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_19) (n:=10) (by decide +kernel) block4210_19_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_19Unit : (win reps4 19 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 19 1 = [[20, 33, 66, 384]] by decide +kernel]
  exact head4210_19
theorem block4210_20_0_11 : part kit data 2 1 0 [20, 33, 72, 130] (win p42_20 0 11) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_20 : [[20, 33, 72, 130]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_20) (n:=11) (by decide +kernel) block4210_20_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_20Unit : (win reps4 20 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 20 1 = [[20, 33, 72, 130]] by decide +kernel]
  exact head4210_20
theorem block4210_21_0_12 : part kit data 2 1 0 [20, 33, 72, 258] (win p42_21 0 12) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_21 : [[20, 33, 72, 258]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_21) (n:=12) (by decide +kernel) block4210_21_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_21Unit : (win reps4 21 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 21 1 = [[20, 33, 72, 258]] by decide +kernel]
  exact head4210_21
theorem block4210_22_0_11 : part kit data 2 1 0 [20, 33, 72, 384] (win p42_22 0 11) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_22 : [[20, 33, 72, 384]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_22) (n:=11) (by decide +kernel) block4210_22_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_22Unit : (win reps4 22 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 22 1 = [[20, 33, 72, 384]] by decide +kernel]
  exact head4210_22
theorem block4210_23_0_10 : part kit data 2 1 0 [33, 66, 136, 260] (win p42_23 0 10) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_23 : [[33, 66, 136, 260]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_23) (n:=10) (by decide +kernel) block4210_23_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_23Unit : (win reps4 23 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 23 1 = [[33, 66, 136, 260]] by decide +kernel]
  exact head4210_23

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4210_24_0_11 : part kit data 2 1 0 [33, 72, 130, 260] (win p42_24 0 11) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_24 : [[33, 72, 130, 260]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_24) (n:=11) (by decide +kernel) block4210_24_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_24Unit : (win reps4 24 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 24 1 = [[33, 72, 130, 260]] by decide +kernel]
  exact head4210_24

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book4210Join_1_3 : (win reps4 1 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head4210_1Unit head4210_2Unit
theorem book4210Join_0_3 : (win reps4 0 3).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head4210_0Unit book4210Join_1_3
theorem book4210Join_4_6 : (win reps4 4 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=4) (n:=1) (m:=1) head4210_4Unit head4210_5Unit
theorem book4210Join_3_6 : (win reps4 3 3).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=3) (n:=1) (m:=2) head4210_3Unit book4210Join_4_6
theorem book4210Join_0_6 : (win reps4 0 6).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=0) (n:=3) (m:=3) book4210Join_0_3 book4210Join_3_6
theorem book4210Join_7_9 : (win reps4 7 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=7) (n:=1) (m:=1) head4210_7Unit head4210_8Unit
theorem book4210Join_6_9 : (win reps4 6 3).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=6) (n:=1) (m:=2) head4210_6Unit book4210Join_7_9
theorem book4210Join_10_12 : (win reps4 10 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=10) (n:=1) (m:=1) head4210_10Unit head4210_11Unit
theorem book4210Join_9_12 : (win reps4 9 3).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=9) (n:=1) (m:=2) head4210_9Unit book4210Join_10_12
theorem book4210Join_6_12 : (win reps4 6 6).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=6) (n:=3) (m:=3) book4210Join_6_9 book4210Join_9_12
theorem book4210Join_0_12 : (win reps4 0 12).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=0) (n:=6) (m:=6) book4210Join_0_6 book4210Join_6_12
theorem book4210Join_13_15 : (win reps4 13 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=13) (n:=1) (m:=1) head4210_13Unit head4210_14Unit
theorem book4210Join_12_15 : (win reps4 12 3).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=12) (n:=1) (m:=2) head4210_12Unit book4210Join_13_15
theorem book4210Join_16_18 : (win reps4 16 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=16) (n:=1) (m:=1) head4210_16Unit head4210_17Unit
theorem book4210Join_15_18 : (win reps4 15 3).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=15) (n:=1) (m:=2) head4210_15Unit book4210Join_16_18
theorem book4210Join_12_18 : (win reps4 12 6).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=12) (n:=3) (m:=3) book4210Join_12_15 book4210Join_15_18
theorem book4210Join_19_21 : (win reps4 19 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=19) (n:=1) (m:=1) head4210_19Unit head4210_20Unit
theorem book4210Join_18_21 : (win reps4 18 3).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=18) (n:=1) (m:=2) head4210_18Unit book4210Join_19_21
theorem book4210Join_21_23 : (win reps4 21 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=21) (n:=1) (m:=1) head4210_21Unit head4210_22Unit
theorem book4210Join_23_25 : (win reps4 23 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=23) (n:=1) (m:=1) head4210_23Unit head4210_24Unit
theorem book4210Join_21_25 : (win reps4 21 4).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=21) (n:=2) (m:=2) book4210Join_21_23 book4210Join_23_25
theorem book4210Join_18_25 : (win reps4 18 7).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=18) (n:=3) (m:=4) book4210Join_18_21 book4210Join_21_25
theorem book4210Join_12_25 : (win reps4 12 13).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=12) (n:=6) (m:=7) book4210Join_12_18 book4210Join_18_25
theorem book4210Join_0_25 : (win reps4 0 25).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=0) (n:=12) (m:=13) book4210Join_0_12 book4210Join_12_25
theorem book4210 : (kit.heads 4).all (rowCheck kit data bundle 4 2 1 0) = true :=
  endAll (xs:=reps4) (n:=25) (by decide +kernel) book4210Join_0_25

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4111_0_0_3 : part kit data 1 1 1 [3, 12, 96, 384] (win p41_0 0 3) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_0 : [[3, 12, 96, 384]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_0) (n:=3) (by decide +kernel) block4111_0_0_3) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_0Unit : (win reps4 0 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 0 1 = [[3, 12, 96, 384]] by decide +kernel]
  exact head4111_0
theorem block4111_1_0_4 : part kit data 1 1 1 [3, 20, 72, 384] (win p41_1 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_1 : [[3, 20, 72, 384]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_1) (n:=4) (by decide +kernel) block4111_1_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_1Unit : (win reps4 1 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 1 1 = [[3, 20, 72, 384]] by decide +kernel]
  exact head4111_1
theorem block4111_2_0_4 : part kit data 1 1 1 [3, 20, 96, 384] (win p41_2 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_2 : [[3, 20, 96, 384]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_2) (n:=4) (by decide +kernel) block4111_2_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_2Unit : (win reps4 2 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 2 1 = [[3, 20, 96, 384]] by decide +kernel]
  exact head4111_2
theorem block4111_3_0_5 : part kit data 1 1 1 [3, 36, 72, 384] (win p41_3 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_3 : [[3, 36, 72, 384]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_3) (n:=5) (by decide +kernel) block4111_3_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_3Unit : (win reps4 3 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 3 1 = [[3, 36, 72, 384]] by decide +kernel]
  exact head4111_3
theorem block4111_4_0_7 : part kit data 1 1 1 [5, 10, 96, 384] (win p41_4 0 7) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_4 : [[5, 10, 96, 384]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_4) (n:=7) (by decide +kernel) block4111_4_0_7) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_4Unit : (win reps4 4 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 4 1 = [[5, 10, 96, 384]] by decide +kernel]
  exact head4111_4
theorem block4111_5_0_4 : part kit data 1 1 1 [5, 18, 72, 384] (win p41_5 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_5 : [[5, 18, 72, 384]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_5) (n:=4) (by decide +kernel) block4111_5_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_5Unit : (win reps4 5 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 5 1 = [[5, 18, 72, 384]] by decide +kernel]
  exact head4111_5
theorem block4111_6_0_4 : part kit data 1 1 1 [5, 18, 96, 384] (win p41_6 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_6 : [[5, 18, 96, 384]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_6) (n:=4) (by decide +kernel) block4111_6_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_6Unit : (win reps4 6 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 6 1 = [[5, 18, 96, 384]] by decide +kernel]
  exact head4111_6
theorem block4111_7_0_5 : part kit data 1 1 1 [5, 24, 34, 384] (win p41_7 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_7 : [[5, 24, 34, 384]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_7) (n:=5) (by decide +kernel) block4111_7_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_7Unit : (win reps4 7 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 7 1 = [[5, 24, 34, 384]] by decide +kernel]
  exact head4111_7

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4111_8_0_5 : part kit data 1 1 1 [5, 24, 66, 384] (win p41_8 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_8 : [[5, 24, 66, 384]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_8) (n:=5) (by decide +kernel) block4111_8_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_8Unit : (win reps4 8 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 8 1 = [[5, 24, 66, 384]] by decide +kernel]
  exact head4111_8
theorem block4111_9_0_4 : part kit data 1 1 1 [5, 24, 96, 384] (win p41_9 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_9 : [[5, 24, 96, 384]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_9) (n:=4) (by decide +kernel) block4111_9_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_9Unit : (win reps4 9 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 9 1 = [[5, 24, 96, 384]] by decide +kernel]
  exact head4111_9
theorem block4111_10_0_5 : part kit data 1 1 1 [5, 34, 72, 384] (win p41_10 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_10 : [[5, 34, 72, 384]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_10) (n:=5) (by decide +kernel) block4111_10_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_10Unit : (win reps4 10 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 10 1 = [[5, 34, 72, 384]] by decide +kernel]
  exact head4111_10
theorem block4111_11_0_4 : part kit data 1 1 1 [12, 17, 34, 384] (win p41_11 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_11 : [[12, 17, 34, 384]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_11) (n:=4) (by decide +kernel) block4111_11_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_11Unit : (win reps4 11 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 11 1 = [[12, 17, 34, 384]] by decide +kernel]
  exact head4111_11
theorem block4111_12_0_4 : part kit data 1 1 1 [12, 17, 96, 384] (win p41_12 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_12 : [[12, 17, 96, 384]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_12) (n:=4) (by decide +kernel) block4111_12_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_12Unit : (win reps4 12 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 12 1 = [[12, 17, 96, 384]] by decide +kernel]
  exact head4111_12
theorem block4111_13_0_4 : part kit data 1 1 1 [12, 33, 66, 384] (win p41_13 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_13 : [[12, 33, 66, 384]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_13) (n:=4) (by decide +kernel) block4111_13_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_13Unit : (win reps4 13 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 13 1 = [[12, 33, 66, 384]] by decide +kernel]
  exact head4111_13
theorem block4111_14_0_4 : part kit data 1 1 1 [17, 34, 72, 260] (win p41_14 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_14 : [[17, 34, 72, 260]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_14) (n:=4) (by decide +kernel) block4111_14_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_14Unit : (win reps4 14 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 14 1 = [[17, 34, 72, 260]] by decide +kernel]
  exact head4111_14
theorem block4111_15_0_6 : part kit data 1 1 1 [17, 34, 72, 384] (win p41_15 0 6) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_15 : [[17, 34, 72, 384]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_15) (n:=6) (by decide +kernel) block4111_15_0_6) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_15Unit : (win reps4 15 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 15 1 = [[17, 34, 72, 384]] by decide +kernel]
  exact head4111_15

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4111_16_0_5 : part kit data 1 1 1 [17, 34, 136, 260] (win p41_16 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_16 : [[17, 34, 136, 260]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_16) (n:=5) (by decide +kernel) block4111_16_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_16Unit : (win reps4 16 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 16 1 = [[17, 34, 136, 260]] by decide +kernel]
  exact head4111_16
theorem block4111_17_0_5 : part kit data 1 1 1 [17, 36, 72, 384] (win p41_17 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_17 : [[17, 36, 72, 384]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_17) (n:=5) (by decide +kernel) block4111_17_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_17Unit : (win reps4 17 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 17 1 = [[17, 36, 72, 384]] by decide +kernel]
  exact head4111_17
theorem block4111_18_0_5 : part kit data 1 1 1 [20, 33, 66, 136] (win p41_18 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_18 : [[20, 33, 66, 136]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_18) (n:=5) (by decide +kernel) block4111_18_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_18Unit : (win reps4 18 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 18 1 = [[20, 33, 66, 136]] by decide +kernel]
  exact head4111_18
theorem block4111_19_0_6 : part kit data 1 1 1 [20, 33, 66, 384] (win p41_19 0 6) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_19 : [[20, 33, 66, 384]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_19) (n:=6) (by decide +kernel) block4111_19_0_6) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_19Unit : (win reps4 19 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 19 1 = [[20, 33, 66, 384]] by decide +kernel]
  exact head4111_19
theorem block4111_20_0_6 : part kit data 1 1 1 [20, 33, 72, 130] (win p41_20 0 6) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_20 : [[20, 33, 72, 130]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_20) (n:=6) (by decide +kernel) block4111_20_0_6) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_20Unit : (win reps4 20 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 20 1 = [[20, 33, 72, 130]] by decide +kernel]
  exact head4111_20
theorem block4111_21_0_5 : part kit data 1 1 1 [20, 33, 72, 258] (win p41_21 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_21 : [[20, 33, 72, 258]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_21) (n:=5) (by decide +kernel) block4111_21_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_21Unit : (win reps4 21 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 21 1 = [[20, 33, 72, 258]] by decide +kernel]
  exact head4111_21
theorem block4111_22_0_6 : part kit data 1 1 1 [20, 33, 72, 384] (win p41_22 0 6) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_22 : [[20, 33, 72, 384]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_22) (n:=6) (by decide +kernel) block4111_22_0_6) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_22Unit : (win reps4 22 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 22 1 = [[20, 33, 72, 384]] by decide +kernel]
  exact head4111_22
theorem block4111_23_0_6 : part kit data 1 1 1 [33, 66, 136, 260] (win p41_23 0 6) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_23 : [[33, 66, 136, 260]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_23) (n:=6) (by decide +kernel) block4111_23_0_6) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_23Unit : (win reps4 23 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 23 1 = [[33, 66, 136, 260]] by decide +kernel]
  exact head4111_23

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4111_24_0_7 : part kit data 1 1 1 [33, 72, 130, 260] (win p41_24 0 7) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_24 : [[33, 72, 130, 260]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_24) (n:=7) (by decide +kernel) block4111_24_0_7) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_24Unit : (win reps4 24 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 24 1 = [[33, 72, 130, 260]] by decide +kernel]
  exact head4111_24

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book4111Join_1_3 : (win reps4 1 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head4111_1Unit head4111_2Unit
theorem book4111Join_0_3 : (win reps4 0 3).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head4111_0Unit book4111Join_1_3
theorem book4111Join_4_6 : (win reps4 4 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=4) (n:=1) (m:=1) head4111_4Unit head4111_5Unit
theorem book4111Join_3_6 : (win reps4 3 3).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=3) (n:=1) (m:=2) head4111_3Unit book4111Join_4_6
theorem book4111Join_0_6 : (win reps4 0 6).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=0) (n:=3) (m:=3) book4111Join_0_3 book4111Join_3_6
theorem book4111Join_7_9 : (win reps4 7 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=7) (n:=1) (m:=1) head4111_7Unit head4111_8Unit
theorem book4111Join_6_9 : (win reps4 6 3).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=6) (n:=1) (m:=2) head4111_6Unit book4111Join_7_9
theorem book4111Join_10_12 : (win reps4 10 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=10) (n:=1) (m:=1) head4111_10Unit head4111_11Unit
theorem book4111Join_9_12 : (win reps4 9 3).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=9) (n:=1) (m:=2) head4111_9Unit book4111Join_10_12
theorem book4111Join_6_12 : (win reps4 6 6).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=6) (n:=3) (m:=3) book4111Join_6_9 book4111Join_9_12
theorem book4111Join_0_12 : (win reps4 0 12).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=0) (n:=6) (m:=6) book4111Join_0_6 book4111Join_6_12
theorem book4111Join_13_15 : (win reps4 13 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=13) (n:=1) (m:=1) head4111_13Unit head4111_14Unit
theorem book4111Join_12_15 : (win reps4 12 3).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=12) (n:=1) (m:=2) head4111_12Unit book4111Join_13_15
theorem book4111Join_16_18 : (win reps4 16 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=16) (n:=1) (m:=1) head4111_16Unit head4111_17Unit
theorem book4111Join_15_18 : (win reps4 15 3).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=15) (n:=1) (m:=2) head4111_15Unit book4111Join_16_18
theorem book4111Join_12_18 : (win reps4 12 6).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=12) (n:=3) (m:=3) book4111Join_12_15 book4111Join_15_18
theorem book4111Join_19_21 : (win reps4 19 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=19) (n:=1) (m:=1) head4111_19Unit head4111_20Unit
theorem book4111Join_18_21 : (win reps4 18 3).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=18) (n:=1) (m:=2) head4111_18Unit book4111Join_19_21
theorem book4111Join_21_23 : (win reps4 21 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=21) (n:=1) (m:=1) head4111_21Unit head4111_22Unit
theorem book4111Join_23_25 : (win reps4 23 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=23) (n:=1) (m:=1) head4111_23Unit head4111_24Unit
theorem book4111Join_21_25 : (win reps4 21 4).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=21) (n:=2) (m:=2) book4111Join_21_23 book4111Join_23_25
theorem book4111Join_18_25 : (win reps4 18 7).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=18) (n:=3) (m:=4) book4111Join_18_21 book4111Join_21_25
theorem book4111Join_12_25 : (win reps4 12 13).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=12) (n:=6) (m:=7) book4111Join_12_18 book4111Join_18_25
theorem book4111Join_0_25 : (win reps4 0 25).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=0) (n:=12) (m:=13) book4111Join_0_12 book4111Join_12_25
theorem book4111 : (kit.heads 4).all (rowCheck kit data bundle 4 1 1 1) = true :=
  endAll (xs:=reps4) (n:=25) (by decide +kernel) book4111Join_0_25

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_0_0_17 : part kit data 3 1 0 [3, 12, 96] (win p33_0 0 17) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_0 : [[3, 12, 96]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_0) (n:=17) (by decide +kernel) block3310_0_0_17) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_0Unit : (win reps3 0 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 0 1 = [[3, 12, 96]] by decide +kernel]
  exact head3310_0
theorem block3310_1_0_20 : part kit data 3 1 0 [3, 20, 72] (win p33_1 0 20) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_1 : [[3, 20, 72]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_1) (n:=20) (by decide +kernel) block3310_1_0_20) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_1Unit : (win reps3 1 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 1 1 = [[3, 20, 72]] by decide +kernel]
  exact head3310_1
theorem block3310_2_0_18 : part kit data 3 1 0 [3, 20, 96] (win p33_2 0 18) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_2 : [[3, 20, 96]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_2) (n:=18) (by decide +kernel) block3310_2_0_18) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_2Unit : (win reps3 2 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 2 1 = [[3, 20, 96]] by decide +kernel]
  exact head3310_2
theorem block3310_3_0_22 : part kit data 3 1 0 [3, 36, 72] (win p33_3 0 22) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_3 : [[3, 36, 72]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_3) (n:=22) (by decide +kernel) block3310_3_0_22) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_3Unit : (win reps3 3 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 3 1 = [[3, 36, 72]] by decide +kernel]
  exact head3310_3
theorem block3310_4_0_22 : part kit data 3 1 0 [3, 36, 136] (win p33_4 0 22) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_4 : [[3, 36, 136]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_4) (n:=22) (by decide +kernel) block3310_4_0_22) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_4Unit : (win reps3 4 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 4 1 = [[3, 36, 136]] by decide +kernel]
  exact head3310_4
theorem block3310_5_0_19 : part kit data 3 1 0 [3, 36, 384] (win p33_5 0 19) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_5 : [[3, 36, 384]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_5) (n:=19) (by decide +kernel) block3310_5_0_19) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_5Unit : (win reps3 5 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 5 1 = [[3, 36, 384]] by decide +kernel]
  exact head3310_5
theorem block3310_6_0_18 : part kit data 3 1 0 [3, 96, 384] (win p33_6 0 18) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_6 : [[3, 96, 384]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_6) (n:=18) (by decide +kernel) block3310_6_0_18) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_6Unit : (win reps3 6 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 6 1 = [[3, 96, 384]] by decide +kernel]
  exact head3310_6
theorem block3310_7_0_22 : part kit data 3 1 0 [5, 10, 96] (win p33_7 0 22) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_7 : [[5, 10, 96]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_7) (n:=22) (by decide +kernel) block3310_7_0_22) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_7Unit : (win reps3 7 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 7 1 = [[5, 10, 96]] by decide +kernel]
  exact head3310_7

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_8_0_23 : part kit data 3 1 0 [5, 18, 72] (win p33_8 0 23) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_8 : [[5, 18, 72]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_8) (n:=23) (by decide +kernel) block3310_8_0_23) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_8Unit : (win reps3 8 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 8 1 = [[5, 18, 72]] by decide +kernel]
  exact head3310_8
theorem block3310_9_0_29 : part kit data 3 1 0 [5, 18, 96] (win p33_9 0 29) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_9 : [[5, 18, 96]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_9) (n:=29) (by decide +kernel) block3310_9_0_29) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_9Unit : (win reps3 9 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 9 1 = [[5, 18, 96]] by decide +kernel]
  exact head3310_9
theorem block3310_10_0_23 : part kit data 3 1 0 [5, 24, 34] (win p33_10 0 23) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_10 : [[5, 24, 34]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_10) (n:=23) (by decide +kernel) block3310_10_0_23) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_10Unit : (win reps3 10 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 10 1 = [[5, 24, 34]] by decide +kernel]
  exact head3310_10
theorem block3310_11_0_24 : part kit data 3 1 0 [5, 24, 66] (win p33_11 0 24) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_11 : [[5, 24, 66]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_11) (n:=24) (by decide +kernel) block3310_11_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_11Unit : (win reps3 11 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 11 1 = [[5, 24, 66]] by decide +kernel]
  exact head3310_11
theorem block3310_12_0_26 : part kit data 3 1 0 [5, 24, 96] (win p33_12 0 26) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_12 : [[5, 24, 96]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_12) (n:=26) (by decide +kernel) block3310_12_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_12Unit : (win reps3 12 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 12 1 = [[5, 24, 96]] by decide +kernel]
  exact head3310_12
theorem block3310_13_0_24 : part kit data 3 1 0 [5, 34, 72] (win p33_13 0 24) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_13 : [[5, 34, 72]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_13) (n:=24) (by decide +kernel) block3310_13_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_13Unit : (win reps3 13 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 13 1 = [[5, 34, 72]] by decide +kernel]
  exact head3310_13
theorem block3310_14_0_25 : part kit data 3 1 0 [5, 34, 136] (win p33_14 0 25) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_14 : [[5, 34, 136]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_14) (n:=25) (by decide +kernel) block3310_14_0_25) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_14Unit : (win reps3 14 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 14 1 = [[5, 34, 136]] by decide +kernel]
  exact head3310_14
theorem block3310_15_0_27 : part kit data 3 1 0 [5, 34, 384] (win p33_15 0 27) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_15 : [[5, 34, 384]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_15) (n:=27) (by decide +kernel) block3310_15_0_27) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_15Unit : (win reps3 15 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 15 1 = [[5, 34, 384]] by decide +kernel]
  exact head3310_15

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_16_0_24 : part kit data 3 1 0 [5, 66, 136] (win p33_16 0 24) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_16 : [[5, 66, 136]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_16) (n:=24) (by decide +kernel) block3310_16_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_16Unit : (win reps3 16 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 16 1 = [[5, 66, 136]] by decide +kernel]
  exact head3310_16
theorem block3310_17_0_21 : part kit data 3 1 0 [5, 66, 384] (win p33_17 0 21) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_17 : [[5, 66, 384]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_17) (n:=21) (by decide +kernel) block3310_17_0_21) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_17Unit : (win reps3 17 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 17 1 = [[5, 66, 384]] by decide +kernel]
  exact head3310_17
theorem block3310_18_0_27 : part kit data 3 1 0 [5, 72, 384] (win p33_18 0 27) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_18 : [[5, 72, 384]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_18) (n:=27) (by decide +kernel) block3310_18_0_27) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_18Unit : (win reps3 18 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 18 1 = [[5, 72, 384]] by decide +kernel]
  exact head3310_18
theorem block3310_19_0_27 : part kit data 3 1 0 [5, 96, 384] (win p33_19 0 27) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_19 : [[5, 96, 384]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_19) (n:=27) (by decide +kernel) block3310_19_0_27) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_19Unit : (win reps3 19 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 19 1 = [[5, 96, 384]] by decide +kernel]
  exact head3310_19
theorem block3310_20_0_23 : part kit data 3 1 0 [12, 17, 34] (win p33_20 0 23) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_20 : [[12, 17, 34]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_20) (n:=23) (by decide +kernel) block3310_20_0_23) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_20Unit : (win reps3 20 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 20 1 = [[12, 17, 34]] by decide +kernel]
  exact head3310_20
theorem block3310_21_0_20 : part kit data 3 1 0 [12, 17, 96] (win p33_21 0 20) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_21 : [[12, 17, 96]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_21) (n:=20) (by decide +kernel) block3310_21_0_20) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_21Unit : (win reps3 21 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 21 1 = [[12, 17, 96]] by decide +kernel]
  exact head3310_21
theorem block3310_22_0_23 : part kit data 3 1 0 [12, 33, 66] (win p33_22 0 23) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_22 : [[12, 33, 66]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_22) (n:=23) (by decide +kernel) block3310_22_0_23) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_22Unit : (win reps3 22 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 22 1 = [[12, 33, 66]] by decide +kernel]
  exact head3310_22
theorem block3310_23_0_24 : part kit data 3 1 0 [12, 33, 130] (win p33_23 0 24) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_23 : [[12, 33, 130]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_23) (n:=24) (by decide +kernel) block3310_23_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_23Unit : (win reps3 23 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 23 1 = [[12, 33, 130]] by decide +kernel]
  exact head3310_23

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_24_0_24 : part kit data 3 1 0 [12, 33, 258] (win p33_24 0 24) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_24 : [[12, 33, 258]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_24) (n:=24) (by decide +kernel) block3310_24_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_24Unit : (win reps3 24 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 24 1 = [[12, 33, 258]] by decide +kernel]
  exact head3310_24
theorem block3310_25_0_26 : part kit data 3 1 0 [12, 33, 384] (win p33_25 0 26) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_25 : [[12, 33, 384]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_25) (n:=26) (by decide +kernel) block3310_25_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_25Unit : (win reps3 25 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 25 1 = [[12, 33, 384]] by decide +kernel]
  exact head3310_25
theorem block3310_26_0_23 : part kit data 3 1 0 [12, 96, 384] (win p33_26 0 23) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_26 : [[12, 96, 384]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_26) (n:=23) (by decide +kernel) block3310_26_0_23) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_26Unit : (win reps3 26 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 26 1 = [[12, 96, 384]] by decide +kernel]
  exact head3310_26
theorem block3310_27_0_25 : part kit data 3 1 0 [17, 34, 72] (win p33_27 0 25) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_27 : [[17, 34, 72]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_27) (n:=25) (by decide +kernel) block3310_27_0_25) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_27Unit : (win reps3 27 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 27 1 = [[17, 34, 72]] by decide +kernel]
  exact head3310_27
theorem block3310_28_0_22 : part kit data 3 1 0 [17, 34, 136] (win p33_28 0 22) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_28 : [[17, 34, 136]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_28) (n:=22) (by decide +kernel) block3310_28_0_22) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_28Unit : (win reps3 28 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 28 1 = [[17, 34, 136]] by decide +kernel]
  exact head3310_28
theorem block3310_29_0_26 : part kit data 3 1 0 [17, 34, 260] (win p33_29 0 26) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_29 : [[17, 34, 260]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_29) (n:=26) (by decide +kernel) block3310_29_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_29Unit : (win reps3 29 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 29 1 = [[17, 34, 260]] by decide +kernel]
  exact head3310_29
theorem block3310_30_0_21 : part kit data 3 1 0 [17, 34, 384] (win p33_30 0 21) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_30 : [[17, 34, 384]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_30) (n:=21) (by decide +kernel) block3310_30_0_21) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_30Unit : (win reps3 30 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 30 1 = [[17, 34, 384]] by decide +kernel]
  exact head3310_30
theorem block3310_31_0_30 : part kit data 3 1 0 [17, 36, 72] (win p33_31 0 30) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_31 : [[17, 36, 72]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_31) (n:=30) (by decide +kernel) block3310_31_0_30) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_31Unit : (win reps3 31 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 31 1 = [[17, 36, 72]] by decide +kernel]
  exact head3310_31

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_32_0_26 : part kit data 3 1 0 [17, 36, 136] (win p33_32 0 26) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_32 : [[17, 36, 136]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_32) (n:=26) (by decide +kernel) block3310_32_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_32Unit : (win reps3 32 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 32 1 = [[17, 36, 136]] by decide +kernel]
  exact head3310_32
theorem block3310_33_0_25 : part kit data 3 1 0 [17, 36, 384] (win p33_33 0 25) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_33 : [[17, 36, 384]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_33) (n:=25) (by decide +kernel) block3310_33_0_25) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_33Unit : (win reps3 33 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 33 1 = [[17, 36, 384]] by decide +kernel]
  exact head3310_33
theorem block3310_34_0_26 : part kit data 3 1 0 [17, 96, 384] (win p33_34 0 26) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_34 : [[17, 96, 384]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_34) (n:=26) (by decide +kernel) block3310_34_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_34Unit : (win reps3 34 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 34 1 = [[17, 96, 384]] by decide +kernel]
  exact head3310_34
theorem block3310_35_0_26 : part kit data 3 1 0 [20, 33, 66] (win p33_35 0 26) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_35 : [[20, 33, 66]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_35) (n:=26) (by decide +kernel) block3310_35_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_35Unit : (win reps3 35 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 35 1 = [[20, 33, 66]] by decide +kernel]
  exact head3310_35
theorem block3310_36_0_27 : part kit data 3 1 0 [20, 33, 72] (win p33_36 0 27) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_36 : [[20, 33, 72]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_36) (n:=27) (by decide +kernel) block3310_36_0_27) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_36Unit : (win reps3 36 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 36 1 = [[20, 33, 72]] by decide +kernel]
  exact head3310_36
theorem block3310_37_0_23 : part kit data 3 1 0 [20, 33, 130] (win p33_37 0 23) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_37 : [[20, 33, 130]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_37) (n:=23) (by decide +kernel) block3310_37_0_23) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_37Unit : (win reps3 37 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 37 1 = [[20, 33, 130]] by decide +kernel]
  exact head3310_37
theorem block3310_38_0_24 : part kit data 3 1 0 [20, 33, 136] (win p33_38 0 24) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_38 : [[20, 33, 136]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_38) (n:=24) (by decide +kernel) block3310_38_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_38Unit : (win reps3 38 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 38 1 = [[20, 33, 136]] by decide +kernel]
  exact head3310_38
theorem block3310_39_0_26 : part kit data 3 1 0 [20, 33, 258] (win p33_39 0 26) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_39 : [[20, 33, 258]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_39) (n:=26) (by decide +kernel) block3310_39_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_39Unit : (win reps3 39 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 39 1 = [[20, 33, 258]] by decide +kernel]
  exact head3310_39

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_40_0_26 : part kit data 3 1 0 [20, 33, 384] (win p33_40 0 26) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_40 : [[20, 33, 384]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_40) (n:=26) (by decide +kernel) block3310_40_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_40Unit : (win reps3 40 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 40 1 = [[20, 33, 384]] by decide +kernel]
  exact head3310_40
theorem block3310_41_0_26 : part kit data 3 1 0 [20, 65, 130] (win p33_41 0 26) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_41 : [[20, 65, 130]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_41) (n:=26) (by decide +kernel) block3310_41_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_41Unit : (win reps3 41 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 41 1 = [[20, 65, 130]] by decide +kernel]
  exact head3310_41
theorem block3310_42_0_25 : part kit data 3 1 0 [20, 65, 136] (win p33_42 0 25) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_42 : [[20, 65, 136]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_42) (n:=25) (by decide +kernel) block3310_42_0_25) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_42Unit : (win reps3 42 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 42 1 = [[20, 65, 136]] by decide +kernel]
  exact head3310_42
theorem block3310_43_0_27 : part kit data 3 1 0 [20, 65, 384] (win p33_43 0 27) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_43 : [[20, 65, 384]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_43) (n:=27) (by decide +kernel) block3310_43_0_27) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_43Unit : (win reps3 43 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 43 1 = [[20, 65, 384]] by decide +kernel]
  exact head3310_43
theorem block3310_44_0_29 : part kit data 3 1 0 [20, 72, 384] (win p33_44 0 29) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_44 : [[20, 72, 384]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_44) (n:=29) (by decide +kernel) block3310_44_0_29) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_44Unit : (win reps3 44 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 44 1 = [[20, 72, 384]] by decide +kernel]
  exact head3310_44
theorem block3310_45_0_26 : part kit data 3 1 0 [20, 96, 384] (win p33_45 0 26) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_45 : [[20, 96, 384]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_45) (n:=26) (by decide +kernel) block3310_45_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_45Unit : (win reps3 45 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 45 1 = [[20, 96, 384]] by decide +kernel]
  exact head3310_45
theorem block3310_46_0_24 : part kit data 3 1 0 [33, 66, 136] (win p33_46 0 24) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_46 : [[33, 66, 136]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_46) (n:=24) (by decide +kernel) block3310_46_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_46Unit : (win reps3 46 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 46 1 = [[33, 66, 136]] by decide +kernel]
  exact head3310_46
theorem block3310_47_0_23 : part kit data 3 1 0 [33, 66, 384] (win p33_47 0 23) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_47 : [[33, 66, 384]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_47) (n:=23) (by decide +kernel) block3310_47_0_23) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_47Unit : (win reps3 47 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 47 1 = [[33, 66, 384]] by decide +kernel]
  exact head3310_47

end EFL13M33Three.QuadNine.OddFour.Tables.Y7
