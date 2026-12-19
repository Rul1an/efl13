module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY9G0
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY9G2
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY9G3
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY9
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4210_8_0_6 : part kit data 2 1 0 [17, 34, 192, 260] (win p42_8 0 6) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_8 : [[17, 34, 192, 260]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_8) (n:=6) (by decide +kernel) block4210_8_0_6) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_8Unit : (win reps4 8 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 8 1 = [[17, 34, 192, 260]] by decide +kernel]
  exact head4210_8
theorem block4210_9_0_7 : part kit data 2 1 0 [17, 40, 66, 132] (win p42_9 0 7) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_9 : [[17, 40, 66, 132]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_9) (n:=7) (by decide +kernel) block4210_9_0_7) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_9Unit : (win reps4 9 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 9 1 = [[17, 40, 66, 132]] by decide +kernel]
  exact head4210_9
theorem block4210_10_0_7 : part kit data 2 1 0 [17, 40, 66, 260] (win p42_10 0 7) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_10 : [[17, 40, 66, 260]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_10) (n:=7) (by decide +kernel) block4210_10_0_7) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_10Unit : (win reps4 10 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 10 1 = [[17, 40, 66, 260]] by decide +kernel]
  exact head4210_10
theorem block4210_11_0_6 : part kit data 2 1 0 [17, 40, 130, 260] (win p42_11 0 6) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_11 : [[17, 40, 130, 260]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_11) (n:=6) (by decide +kernel) block4210_11_0_6) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_11Unit : (win reps4 11 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 11 1 = [[17, 40, 130, 260]] by decide +kernel]
  exact head4210_11
theorem block4210_12_0_5 : part kit data 2 1 0 [17, 40, 192, 260] (win p42_12 0 5) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_12 : [[17, 40, 192, 260]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_12) (n:=5) (by decide +kernel) block4210_12_0_5) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_12Unit : (win reps4 12 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 12 1 = [[17, 40, 192, 260]] by decide +kernel]
  exact head4210_12

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY9

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY9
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
theorem book4210Join_9_11 : (win reps4 9 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=9) (n:=1) (m:=1) head4210_9Unit head4210_10Unit
theorem book4210Join_11_13 : (win reps4 11 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=11) (n:=1) (m:=1) head4210_11Unit head4210_12Unit
theorem book4210Join_9_13 : (win reps4 9 4).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=9) (n:=2) (m:=2) book4210Join_9_11 book4210Join_11_13
theorem book4210Join_6_13 : (win reps4 6 7).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=6) (n:=3) (m:=4) book4210Join_6_9 book4210Join_9_13
theorem book4210Join_0_13 : (win reps4 0 13).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=0) (n:=6) (m:=7) book4210Join_0_6 book4210Join_6_13
theorem book4210 : (kit.heads 4).all (rowCheck kit data bundle 4 2 1 0) = true :=
  endAll (xs:=reps4) (n:=13) (by decide +kernel) book4210Join_0_13

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY9

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY9
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4111_0_0_3 : part kit data 1 1 1 [5, 10, 48, 192] (win p41_0 0 3) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_0 : [[5, 10, 48, 192]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_0) (n:=3) (by decide +kernel) block4111_0_0_3) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_0Unit : (win reps4 0 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 0 1 = [[5, 10, 48, 192]] by decide +kernel]
  exact head4111_0
theorem block4111_1_0_2 : part kit data 1 1 1 [5, 18, 40, 192] (win p41_1 0 2) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_1 : [[5, 18, 40, 192]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_1) (n:=2) (by decide +kernel) block4111_1_0_2) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_1Unit : (win reps4 1 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 1 1 = [[5, 18, 40, 192]] by decide +kernel]
  exact head4111_1
theorem block4111_2_0_2 : part kit data 1 1 1 [5, 18, 192, 264] (win p41_2 0 2) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_2 : [[5, 18, 192, 264]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_2) (n:=2) (by decide +kernel) block4111_2_0_2) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_2Unit : (win reps4 2 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 2 1 = [[5, 18, 192, 264]] by decide +kernel]
  exact head4111_2
theorem block4111_3_0_2 : part kit data 1 1 1 [5, 34, 192, 264] (win p41_3 0 2) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_3 : [[5, 34, 192, 264]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_3) (n:=2) (by decide +kernel) block4111_3_0_2) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_3Unit : (win reps4 3 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 3 1 = [[5, 34, 192, 264]] by decide +kernel]
  exact head4111_3
theorem block4111_4_0_3 : part kit data 1 1 1 [5, 48, 192, 264] (win p41_4 0 3) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_4 : [[5, 48, 192, 264]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_4) (n:=3) (by decide +kernel) block4111_4_0_3) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_4Unit : (win reps4 4 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 4 1 = [[5, 48, 192, 264]] by decide +kernel]
  exact head4111_4
theorem block4111_5_0_2 : part kit data 1 1 1 [12, 17, 34, 192] (win p41_5 0 2) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_5 : [[12, 17, 34, 192]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_5) (n:=2) (by decide +kernel) block4111_5_0_2) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_5Unit : (win reps4 5 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 5 1 = [[12, 17, 34, 192]] by decide +kernel]
  exact head4111_5
theorem block4111_6_0_3 : part kit data 1 1 1 [17, 34, 72, 132] (win p41_6 0 3) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_6 : [[17, 34, 72, 132]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_6) (n:=3) (by decide +kernel) block4111_6_0_3) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_6Unit : (win reps4 6 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 6 1 = [[17, 34, 72, 132]] by decide +kernel]
  exact head4111_6
theorem block4111_7_0_3 : part kit data 1 1 1 [17, 34, 72, 260] (win p41_7 0 3) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_7 : [[17, 34, 72, 260]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_7) (n:=3) (by decide +kernel) block4111_7_0_3) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_7Unit : (win reps4 7 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 7 1 = [[17, 34, 72, 260]] by decide +kernel]
  exact head4111_7

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY9

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY9
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4111_8_0_3 : part kit data 1 1 1 [17, 34, 192, 260] (win p41_8 0 3) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_8 : [[17, 34, 192, 260]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_8) (n:=3) (by decide +kernel) block4111_8_0_3) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_8Unit : (win reps4 8 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 8 1 = [[17, 34, 192, 260]] by decide +kernel]
  exact head4111_8
theorem block4111_9_0_3 : part kit data 1 1 1 [17, 40, 66, 132] (win p41_9 0 3) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_9 : [[17, 40, 66, 132]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_9) (n:=3) (by decide +kernel) block4111_9_0_3) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_9Unit : (win reps4 9 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 9 1 = [[17, 40, 66, 132]] by decide +kernel]
  exact head4111_9
theorem block4111_10_0_2 : part kit data 1 1 1 [17, 40, 66, 260] (win p41_10 0 2) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_10 : [[17, 40, 66, 260]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_10) (n:=2) (by decide +kernel) block4111_10_0_2) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_10Unit : (win reps4 10 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 10 1 = [[17, 40, 66, 260]] by decide +kernel]
  exact head4111_10
theorem block4111_11_0_3 : part kit data 1 1 1 [17, 40, 130, 260] (win p41_11 0 3) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_11 : [[17, 40, 130, 260]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_11) (n:=3) (by decide +kernel) block4111_11_0_3) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_11Unit : (win reps4 11 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 11 1 = [[17, 40, 130, 260]] by decide +kernel]
  exact head4111_11
theorem block4111_12_0_2 : part kit data 1 1 1 [17, 40, 192, 260] (win p41_12 0 2) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_12 : [[17, 40, 192, 260]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_12) (n:=2) (by decide +kernel) block4111_12_0_2) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_12Unit : (win reps4 12 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 12 1 = [[17, 40, 192, 260]] by decide +kernel]
  exact head4111_12

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY9

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY9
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
theorem book4111Join_9_11 : (win reps4 9 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=9) (n:=1) (m:=1) head4111_9Unit head4111_10Unit
theorem book4111Join_11_13 : (win reps4 11 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=11) (n:=1) (m:=1) head4111_11Unit head4111_12Unit
theorem book4111Join_9_13 : (win reps4 9 4).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=9) (n:=2) (m:=2) book4111Join_9_11 book4111Join_11_13
theorem book4111Join_6_13 : (win reps4 6 7).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=6) (n:=3) (m:=4) book4111Join_6_9 book4111Join_9_13
theorem book4111Join_0_13 : (win reps4 0 13).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=0) (n:=6) (m:=7) book4111Join_0_6 book4111Join_6_13
theorem book4111 : (kit.heads 4).all (rowCheck kit data bundle 4 1 1 1) = true :=
  endAll (xs:=reps4) (n:=13) (by decide +kernel) book4111Join_0_13

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY9
