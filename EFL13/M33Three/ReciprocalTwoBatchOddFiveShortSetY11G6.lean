module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY11G3
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY11
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4300_24_0_7 : part kit data 3 0 0 [48, 66, 136, 260] (win p43_24 0 7) 1532495540865888858358347027150309183618739122183602175 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_24 : [[48, 66, 136, 260]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_24) (n:=7) (by decide +kernel) block4300_24_0_7) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_24Unit : (win reps4 24 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 24 1 = [[48, 66, 136, 260]] by decide +kernel]
  exact head4300_24
theorem block4300_25_0_6 : part kit data 3 0 0 [48, 68, 136, 257] (win p43_25 0 6) 1532495540865888858358347027150309183618739122183602175 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_25 : [[48, 68, 136, 257]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_25) (n:=6) (by decide +kernel) block4300_25_0_6) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_25Unit : (win reps4 25 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 25 1 = [[48, 68, 136, 257]] by decide +kernel]
  exact head4300_25

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY11

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY11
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
theorem book4300Join_9_11 : (win reps4 9 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=9) (n:=1) (m:=1) head4300_9Unit head4300_10Unit
theorem book4300Join_11_13 : (win reps4 11 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=11) (n:=1) (m:=1) head4300_11Unit head4300_12Unit
theorem book4300Join_9_13 : (win reps4 9 4).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=9) (n:=2) (m:=2) book4300Join_9_11 book4300Join_11_13
theorem book4300Join_6_13 : (win reps4 6 7).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=6) (n:=3) (m:=4) book4300Join_6_9 book4300Join_9_13
theorem book4300Join_0_13 : (win reps4 0 13).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=0) (n:=6) (m:=7) book4300Join_0_6 book4300Join_6_13
theorem book4300Join_14_16 : (win reps4 14 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=14) (n:=1) (m:=1) head4300_14Unit head4300_15Unit
theorem book4300Join_13_16 : (win reps4 13 3).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=13) (n:=1) (m:=2) head4300_13Unit book4300Join_14_16
theorem book4300Join_17_19 : (win reps4 17 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=17) (n:=1) (m:=1) head4300_17Unit head4300_18Unit
theorem book4300Join_16_19 : (win reps4 16 3).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=16) (n:=1) (m:=2) head4300_16Unit book4300Join_17_19
theorem book4300Join_13_19 : (win reps4 13 6).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=13) (n:=3) (m:=3) book4300Join_13_16 book4300Join_16_19
theorem book4300Join_20_22 : (win reps4 20 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=20) (n:=1) (m:=1) head4300_20Unit head4300_21Unit
theorem book4300Join_19_22 : (win reps4 19 3).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=19) (n:=1) (m:=2) head4300_19Unit book4300Join_20_22
theorem book4300Join_22_24 : (win reps4 22 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=22) (n:=1) (m:=1) head4300_22Unit head4300_23Unit
theorem book4300Join_24_26 : (win reps4 24 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=24) (n:=1) (m:=1) head4300_24Unit head4300_25Unit
theorem book4300Join_22_26 : (win reps4 22 4).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=22) (n:=2) (m:=2) book4300Join_22_24 book4300Join_24_26
theorem book4300Join_19_26 : (win reps4 19 7).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=19) (n:=3) (m:=4) book4300Join_19_22 book4300Join_22_26
theorem book4300Join_13_26 : (win reps4 13 13).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=13) (n:=6) (m:=7) book4300Join_13_19 book4300Join_19_26
theorem book4300Join_0_26 : (win reps4 0 26).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=0) (n:=13) (m:=13) book4300Join_0_13 book4300Join_13_26
theorem book4300 : (kit.heads 4).all (rowCheck kit data bundle 4 3 0 0) = true :=
  endAll (xs:=reps4) (n:=26) (by decide +kernel) book4300Join_0_26

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY11

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY11
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4210_0_0_7 : part kit data 2 1 0 [3, 48, 68, 136] (win p42_0 0 7) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_0 : [[3, 48, 68, 136]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_0) (n:=7) (by decide +kernel) block4210_0_0_7) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_0Unit : (win reps4 0 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 0 1 = [[3, 48, 68, 136]] by decide +kernel]
  exact head4210_0
theorem block4210_1_0_7 : part kit data 2 1 0 [3, 48, 136, 260] (win p42_1 0 7) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_1 : [[3, 48, 136, 260]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_1) (n:=7) (by decide +kernel) block4210_1_0_7) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_1Unit : (win reps4 1 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 1 1 = [[3, 48, 136, 260]] by decide +kernel]
  exact head4210_1
theorem block4210_2_0_6 : part kit data 2 1 0 [5, 48, 66, 136] (win p42_2 0 6) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_2 : [[5, 48, 66, 136]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_2) (n:=6) (by decide +kernel) block4210_2_0_6) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_2Unit : (win reps4 2 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 2 1 = [[5, 48, 66, 136]] by decide +kernel]
  exact head4210_2
theorem block4210_3_0_5 : part kit data 2 1 0 [6, 48, 65, 136] (win p42_3 0 5) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_3 : [[6, 48, 65, 136]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_3) (n:=5) (by decide +kernel) block4210_3_0_5) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_3Unit : (win reps4 3 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 3 1 = [[6, 48, 65, 136]] by decide +kernel]
  exact head4210_3
theorem block4210_4_0_7 : part kit data 2 1 0 [6, 48, 72, 129] (win p42_4 0 7) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_4 : [[6, 48, 72, 129]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_4) (n:=7) (by decide +kernel) block4210_4_0_7) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_4Unit : (win reps4 4 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 4 1 = [[6, 48, 72, 129]] by decide +kernel]
  exact head4210_4
theorem block4210_5_0_7 : part kit data 2 1 0 [6, 48, 72, 257] (win p42_5 0 7) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_5 : [[6, 48, 72, 257]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_5) (n:=7) (by decide +kernel) block4210_5_0_7) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_5Unit : (win reps4 5 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 5 1 = [[6, 48, 72, 257]] by decide +kernel]
  exact head4210_5
theorem block4210_6_0_7 : part kit data 2 1 0 [6, 48, 136, 257] (win p42_6 0 7) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_6 : [[6, 48, 136, 257]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_6) (n:=7) (by decide +kernel) block4210_6_0_7) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_6Unit : (win reps4 6 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 6 1 = [[6, 48, 136, 257]] by decide +kernel]
  exact head4210_6
theorem block4210_7_0_9 : part kit data 2 1 0 [12, 48, 66, 129] (win p42_7 0 9) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_7 : [[12, 48, 66, 129]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_7) (n:=9) (by decide +kernel) block4210_7_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_7Unit : (win reps4 7 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 7 1 = [[12, 48, 66, 129]] by decide +kernel]
  exact head4210_7

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY11

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY11
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4210_8_0_7 : part kit data 2 1 0 [17, 34, 68, 136] (win p42_8 0 7) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_8 : [[17, 34, 68, 136]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_8) (n:=7) (by decide +kernel) block4210_8_0_7) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_8Unit : (win reps4 8 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 8 1 = [[17, 34, 68, 136]] by decide +kernel]
  exact head4210_8
theorem block4210_9_0_7 : part kit data 2 1 0 [17, 34, 72, 260] (win p42_9 0 7) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_9 : [[17, 34, 72, 260]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_9) (n:=7) (by decide +kernel) block4210_9_0_7) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_9Unit : (win reps4 9 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 9 1 = [[17, 34, 72, 260]] by decide +kernel]
  exact head4210_9
theorem block4210_10_0_6 : part kit data 2 1 0 [17, 34, 136, 260] (win p42_10 0 6) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_10 : [[17, 34, 136, 260]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_10) (n:=6) (by decide +kernel) block4210_10_0_6) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_10Unit : (win reps4 10 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 10 1 = [[17, 34, 136, 260]] by decide +kernel]
  exact head4210_10
theorem block4210_11_0_6 : part kit data 2 1 0 [17, 36, 66, 136] (win p42_11 0 6) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_11 : [[17, 36, 66, 136]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_11) (n:=6) (by decide +kernel) block4210_11_0_6) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_11Unit : (win reps4 11 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 11 1 = [[17, 36, 66, 136]] by decide +kernel]
  exact head4210_11
theorem block4210_12_0_5 : part kit data 2 1 0 [17, 66, 136, 260] (win p42_12 0 5) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_12 : [[17, 66, 136, 260]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_12) (n:=5) (by decide +kernel) block4210_12_0_5) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_12Unit : (win reps4 12 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 12 1 = [[17, 66, 136, 260]] by decide +kernel]
  exact head4210_12
theorem block4210_13_0_9 : part kit data 2 1 0 [18, 36, 65, 136] (win p42_13 0 9) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_13 : [[18, 36, 65, 136]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_13) (n:=9) (by decide +kernel) block4210_13_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_13Unit : (win reps4 13 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 13 1 = [[18, 36, 65, 136]] by decide +kernel]
  exact head4210_13
theorem block4210_14_0_7 : part kit data 2 1 0 [18, 36, 72, 129] (win p42_14 0 7) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_14 : [[18, 36, 72, 129]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_14) (n:=7) (by decide +kernel) block4210_14_0_7) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_14Unit : (win reps4 14 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 14 1 = [[18, 36, 72, 129]] by decide +kernel]
  exact head4210_14
theorem block4210_15_0_7 : part kit data 2 1 0 [18, 36, 72, 257] (win p42_15 0 7) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_15 : [[18, 36, 72, 257]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_15) (n:=7) (by decide +kernel) block4210_15_0_7) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_15Unit : (win reps4 15 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 15 1 = [[18, 36, 72, 257]] by decide +kernel]
  exact head4210_15

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY11

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY11
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4210_16_0_10 : part kit data 2 1 0 [18, 36, 136, 257] (win p42_16 0 10) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_16 : [[18, 36, 136, 257]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_16) (n:=10) (by decide +kernel) block4210_16_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_16Unit : (win reps4 16 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 16 1 = [[18, 36, 136, 257]] by decide +kernel]
  exact head4210_16
theorem block4210_17_0_5 : part kit data 2 1 0 [18, 65, 136, 260] (win p42_17 0 5) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_17 : [[18, 65, 136, 260]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_17) (n:=5) (by decide +kernel) block4210_17_0_5) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_17Unit : (win reps4 17 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 17 1 = [[18, 65, 136, 260]] by decide +kernel]
  exact head4210_17
theorem block4210_18_0_7 : part kit data 2 1 0 [18, 68, 136, 257] (win p42_18 0 7) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_18 : [[18, 68, 136, 257]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_18) (n:=7) (by decide +kernel) block4210_18_0_7) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_18Unit : (win reps4 18 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 18 1 = [[18, 68, 136, 257]] by decide +kernel]
  exact head4210_18
theorem block4210_19_0_6 : part kit data 2 1 0 [18, 72, 129, 260] (win p42_19 0 6) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_19 : [[18, 72, 129, 260]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_19) (n:=6) (by decide +kernel) block4210_19_0_6) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_19Unit : (win reps4 19 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 19 1 = [[18, 72, 129, 260]] by decide +kernel]
  exact head4210_19
theorem block4210_20_0_6 : part kit data 2 1 0 [24, 36, 66, 129] (win p42_20 0 6) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_20 : [[24, 36, 66, 129]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_20) (n:=6) (by decide +kernel) block4210_20_0_6) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_20Unit : (win reps4 20 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 20 1 = [[24, 36, 66, 129]] by decide +kernel]
  exact head4210_20
theorem block4210_21_0_8 : part kit data 2 1 0 [24, 66, 129, 260] (win p42_21 0 8) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_21 : [[24, 66, 129, 260]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_21) (n:=8) (by decide +kernel) block4210_21_0_8) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_21Unit : (win reps4 21 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 21 1 = [[24, 66, 129, 260]] by decide +kernel]
  exact head4210_21
theorem block4210_22_0_6 : part kit data 2 1 0 [48, 65, 136, 260] (win p42_22 0 6) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_22 : [[48, 65, 136, 260]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_22) (n:=6) (by decide +kernel) block4210_22_0_6) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_22Unit : (win reps4 22 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 22 1 = [[48, 65, 136, 260]] by decide +kernel]
  exact head4210_22
theorem block4210_23_0_6 : part kit data 2 1 0 [48, 66, 129, 260] (win p42_23 0 6) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_23 : [[48, 66, 129, 260]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_23) (n:=6) (by decide +kernel) block4210_23_0_6) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_23Unit : (win reps4 23 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 23 1 = [[48, 66, 129, 260]] by decide +kernel]
  exact head4210_23

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY11

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY11
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4210_24_0_6 : part kit data 2 1 0 [48, 66, 136, 260] (win p42_24 0 6) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_24 : [[48, 66, 136, 260]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_24) (n:=6) (by decide +kernel) block4210_24_0_6) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_24Unit : (win reps4 24 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 24 1 = [[48, 66, 136, 260]] by decide +kernel]
  exact head4210_24
theorem block4210_25_0_5 : part kit data 2 1 0 [48, 68, 136, 257] (win p42_25 0 5) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_25 : [[48, 68, 136, 257]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_25) (n:=5) (by decide +kernel) block4210_25_0_5) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_25Unit : (win reps4 25 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 25 1 = [[48, 68, 136, 257]] by decide +kernel]
  exact head4210_25

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY11

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY11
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
theorem book4210Join_14_16 : (win reps4 14 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=14) (n:=1) (m:=1) head4210_14Unit head4210_15Unit
theorem book4210Join_13_16 : (win reps4 13 3).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=13) (n:=1) (m:=2) head4210_13Unit book4210Join_14_16
theorem book4210Join_17_19 : (win reps4 17 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=17) (n:=1) (m:=1) head4210_17Unit head4210_18Unit
theorem book4210Join_16_19 : (win reps4 16 3).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=16) (n:=1) (m:=2) head4210_16Unit book4210Join_17_19
theorem book4210Join_13_19 : (win reps4 13 6).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=13) (n:=3) (m:=3) book4210Join_13_16 book4210Join_16_19
theorem book4210Join_20_22 : (win reps4 20 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=20) (n:=1) (m:=1) head4210_20Unit head4210_21Unit
theorem book4210Join_19_22 : (win reps4 19 3).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=19) (n:=1) (m:=2) head4210_19Unit book4210Join_20_22
theorem book4210Join_22_24 : (win reps4 22 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=22) (n:=1) (m:=1) head4210_22Unit head4210_23Unit
theorem book4210Join_24_26 : (win reps4 24 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=24) (n:=1) (m:=1) head4210_24Unit head4210_25Unit
theorem book4210Join_22_26 : (win reps4 22 4).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=22) (n:=2) (m:=2) book4210Join_22_24 book4210Join_24_26
theorem book4210Join_19_26 : (win reps4 19 7).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=19) (n:=3) (m:=4) book4210Join_19_22 book4210Join_22_26
theorem book4210Join_13_26 : (win reps4 13 13).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=13) (n:=6) (m:=7) book4210Join_13_19 book4210Join_19_26
theorem book4210Join_0_26 : (win reps4 0 26).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=0) (n:=13) (m:=13) book4210Join_0_13 book4210Join_13_26
theorem book4210 : (kit.heads 4).all (rowCheck kit data bundle 4 2 1 0) = true :=
  endAll (xs:=reps4) (n:=26) (by decide +kernel) book4210Join_0_26

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY11

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY11
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4111_0_0_3 : part kit data 1 1 1 [3, 48, 68, 136] (win p41_0 0 3) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_0 : [[3, 48, 68, 136]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_0) (n:=3) (by decide +kernel) block4111_0_0_3) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_0Unit : (win reps4 0 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 0 1 = [[3, 48, 68, 136]] by decide +kernel]
  exact head4111_0
theorem block4111_1_0_4 : part kit data 1 1 1 [3, 48, 136, 260] (win p41_1 0 4) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_1 : [[3, 48, 136, 260]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_1) (n:=4) (by decide +kernel) block4111_1_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_1Unit : (win reps4 1 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 1 1 = [[3, 48, 136, 260]] by decide +kernel]
  exact head4111_1
theorem block4111_2_0_3 : part kit data 1 1 1 [5, 48, 66, 136] (win p41_2 0 3) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_2 : [[5, 48, 66, 136]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_2) (n:=3) (by decide +kernel) block4111_2_0_3) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_2Unit : (win reps4 2 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 2 1 = [[5, 48, 66, 136]] by decide +kernel]
  exact head4111_2
theorem block4111_3_0_2 : part kit data 1 1 1 [6, 48, 65, 136] (win p41_3 0 2) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_3 : [[6, 48, 65, 136]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_3) (n:=2) (by decide +kernel) block4111_3_0_2) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_3Unit : (win reps4 3 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 3 1 = [[6, 48, 65, 136]] by decide +kernel]
  exact head4111_3
theorem block4111_4_0_3 : part kit data 1 1 1 [6, 48, 72, 129] (win p41_4 0 3) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_4 : [[6, 48, 72, 129]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_4) (n:=3) (by decide +kernel) block4111_4_0_3) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_4Unit : (win reps4 4 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 4 1 = [[6, 48, 72, 129]] by decide +kernel]
  exact head4111_4
theorem block4111_5_0_3 : part kit data 1 1 1 [6, 48, 72, 257] (win p41_5 0 3) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_5 : [[6, 48, 72, 257]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_5) (n:=3) (by decide +kernel) block4111_5_0_3) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_5Unit : (win reps4 5 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 5 1 = [[6, 48, 72, 257]] by decide +kernel]
  exact head4111_5
theorem block4111_6_0_3 : part kit data 1 1 1 [6, 48, 136, 257] (win p41_6 0 3) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_6 : [[6, 48, 136, 257]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_6) (n:=3) (by decide +kernel) block4111_6_0_3) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_6Unit : (win reps4 6 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 6 1 = [[6, 48, 136, 257]] by decide +kernel]
  exact head4111_6
theorem block4111_7_0_3 : part kit data 1 1 1 [12, 48, 66, 129] (win p41_7 0 3) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_7 : [[12, 48, 66, 129]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_7) (n:=3) (by decide +kernel) block4111_7_0_3) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_7Unit : (win reps4 7 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 7 1 = [[12, 48, 66, 129]] by decide +kernel]
  exact head4111_7

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY11

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY11
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4111_8_0_2 : part kit data 1 1 1 [17, 34, 68, 136] (win p41_8 0 2) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_8 : [[17, 34, 68, 136]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_8) (n:=2) (by decide +kernel) block4111_8_0_2) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_8Unit : (win reps4 8 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 8 1 = [[17, 34, 68, 136]] by decide +kernel]
  exact head4111_8
theorem block4111_9_0_3 : part kit data 1 1 1 [17, 34, 72, 260] (win p41_9 0 3) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_9 : [[17, 34, 72, 260]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_9) (n:=3) (by decide +kernel) block4111_9_0_3) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_9Unit : (win reps4 9 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 9 1 = [[17, 34, 72, 260]] by decide +kernel]
  exact head4111_9
theorem block4111_10_0_3 : part kit data 1 1 1 [17, 34, 136, 260] (win p41_10 0 3) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_10 : [[17, 34, 136, 260]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_10) (n:=3) (by decide +kernel) block4111_10_0_3) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_10Unit : (win reps4 10 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 10 1 = [[17, 34, 136, 260]] by decide +kernel]
  exact head4111_10
theorem block4111_11_0_2 : part kit data 1 1 1 [17, 36, 66, 136] (win p41_11 0 2) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_11 : [[17, 36, 66, 136]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_11) (n:=2) (by decide +kernel) block4111_11_0_2) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_11Unit : (win reps4 11 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 11 1 = [[17, 36, 66, 136]] by decide +kernel]
  exact head4111_11
theorem block4111_12_0_3 : part kit data 1 1 1 [17, 66, 136, 260] (win p41_12 0 3) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_12 : [[17, 66, 136, 260]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_12) (n:=3) (by decide +kernel) block4111_12_0_3) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_12Unit : (win reps4 12 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 12 1 = [[17, 66, 136, 260]] by decide +kernel]
  exact head4111_12
theorem block4111_13_0_4 : part kit data 1 1 1 [18, 36, 65, 136] (win p41_13 0 4) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_13 : [[18, 36, 65, 136]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_13) (n:=4) (by decide +kernel) block4111_13_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_13Unit : (win reps4 13 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 13 1 = [[18, 36, 65, 136]] by decide +kernel]
  exact head4111_13
theorem block4111_14_0_3 : part kit data 1 1 1 [18, 36, 72, 129] (win p41_14 0 3) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_14 : [[18, 36, 72, 129]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_14) (n:=3) (by decide +kernel) block4111_14_0_3) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_14Unit : (win reps4 14 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 14 1 = [[18, 36, 72, 129]] by decide +kernel]
  exact head4111_14
theorem block4111_15_0_3 : part kit data 1 1 1 [18, 36, 72, 257] (win p41_15 0 3) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_15 : [[18, 36, 72, 257]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_15) (n:=3) (by decide +kernel) block4111_15_0_3) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_15Unit : (win reps4 15 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 15 1 = [[18, 36, 72, 257]] by decide +kernel]
  exact head4111_15

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY11

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY11
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4111_16_0_4 : part kit data 1 1 1 [18, 36, 136, 257] (win p41_16 0 4) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_16 : [[18, 36, 136, 257]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_16) (n:=4) (by decide +kernel) block4111_16_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_16Unit : (win reps4 16 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 16 1 = [[18, 36, 136, 257]] by decide +kernel]
  exact head4111_16
theorem block4111_17_0_3 : part kit data 1 1 1 [18, 65, 136, 260] (win p41_17 0 3) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_17 : [[18, 65, 136, 260]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_17) (n:=3) (by decide +kernel) block4111_17_0_3) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_17Unit : (win reps4 17 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 17 1 = [[18, 65, 136, 260]] by decide +kernel]
  exact head4111_17
theorem block4111_18_0_3 : part kit data 1 1 1 [18, 68, 136, 257] (win p41_18 0 3) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_18 : [[18, 68, 136, 257]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_18) (n:=3) (by decide +kernel) block4111_18_0_3) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_18Unit : (win reps4 18 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 18 1 = [[18, 68, 136, 257]] by decide +kernel]
  exact head4111_18
theorem block4111_19_0_3 : part kit data 1 1 1 [18, 72, 129, 260] (win p41_19 0 3) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_19 : [[18, 72, 129, 260]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_19) (n:=3) (by decide +kernel) block4111_19_0_3) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_19Unit : (win reps4 19 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 19 1 = [[18, 72, 129, 260]] by decide +kernel]
  exact head4111_19
theorem block4111_20_0_3 : part kit data 1 1 1 [24, 36, 66, 129] (win p41_20 0 3) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_20 : [[24, 36, 66, 129]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_20) (n:=3) (by decide +kernel) block4111_20_0_3) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_20Unit : (win reps4 20 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 20 1 = [[24, 36, 66, 129]] by decide +kernel]
  exact head4111_20
theorem block4111_21_0_3 : part kit data 1 1 1 [24, 66, 129, 260] (win p41_21 0 3) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_21 : [[24, 66, 129, 260]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_21) (n:=3) (by decide +kernel) block4111_21_0_3) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_21Unit : (win reps4 21 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 21 1 = [[24, 66, 129, 260]] by decide +kernel]
  exact head4111_21
theorem block4111_22_0_2 : part kit data 1 1 1 [48, 65, 136, 260] (win p41_22 0 2) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_22 : [[48, 65, 136, 260]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_22) (n:=2) (by decide +kernel) block4111_22_0_2) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_22Unit : (win reps4 22 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 22 1 = [[48, 65, 136, 260]] by decide +kernel]
  exact head4111_22
theorem block4111_23_0_2 : part kit data 1 1 1 [48, 66, 129, 260] (win p41_23 0 2) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_23 : [[48, 66, 129, 260]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_23) (n:=2) (by decide +kernel) block4111_23_0_2) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_23Unit : (win reps4 23 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 23 1 = [[48, 66, 129, 260]] by decide +kernel]
  exact head4111_23

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY11

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY11
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4111_24_0_4 : part kit data 1 1 1 [48, 66, 136, 260] (win p41_24 0 4) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_24 : [[48, 66, 136, 260]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_24) (n:=4) (by decide +kernel) block4111_24_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_24Unit : (win reps4 24 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 24 1 = [[48, 66, 136, 260]] by decide +kernel]
  exact head4111_24
theorem block4111_25_0_2 : part kit data 1 1 1 [48, 68, 136, 257] (win p41_25 0 2) 2097151 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_25 : [[48, 68, 136, 257]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_25) (n:=2) (by decide +kernel) block4111_25_0_2) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_25Unit : (win reps4 25 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 25 1 = [[48, 68, 136, 257]] by decide +kernel]
  exact head4111_25

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY11

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY11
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
theorem book4111Join_14_16 : (win reps4 14 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=14) (n:=1) (m:=1) head4111_14Unit head4111_15Unit
theorem book4111Join_13_16 : (win reps4 13 3).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=13) (n:=1) (m:=2) head4111_13Unit book4111Join_14_16
theorem book4111Join_17_19 : (win reps4 17 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=17) (n:=1) (m:=1) head4111_17Unit head4111_18Unit
theorem book4111Join_16_19 : (win reps4 16 3).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=16) (n:=1) (m:=2) head4111_16Unit book4111Join_17_19
theorem book4111Join_13_19 : (win reps4 13 6).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=13) (n:=3) (m:=3) book4111Join_13_16 book4111Join_16_19
theorem book4111Join_20_22 : (win reps4 20 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=20) (n:=1) (m:=1) head4111_20Unit head4111_21Unit
theorem book4111Join_19_22 : (win reps4 19 3).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=19) (n:=1) (m:=2) head4111_19Unit book4111Join_20_22
theorem book4111Join_22_24 : (win reps4 22 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=22) (n:=1) (m:=1) head4111_22Unit head4111_23Unit
theorem book4111Join_24_26 : (win reps4 24 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=24) (n:=1) (m:=1) head4111_24Unit head4111_25Unit
theorem book4111Join_22_26 : (win reps4 22 4).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=22) (n:=2) (m:=2) book4111Join_22_24 book4111Join_24_26
theorem book4111Join_19_26 : (win reps4 19 7).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=19) (n:=3) (m:=4) book4111Join_19_22 book4111Join_22_26
theorem book4111Join_13_26 : (win reps4 13 13).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=13) (n:=6) (m:=7) book4111Join_13_19 book4111Join_19_26
theorem book4111Join_0_26 : (win reps4 0 26).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=0) (n:=13) (m:=13) book4111Join_0_13 book4111Join_13_26
theorem book4111 : (kit.heads 4).all (rowCheck kit data bundle 4 1 1 1) = true :=
  endAll (xs:=reps4) (n:=26) (by decide +kernel) book4111Join_0_26

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY11
