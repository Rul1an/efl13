module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY9G0
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY9G2
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY9G6
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY9G7
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY9
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_32_0_12 : part kit data 2 2 0 [20, 40, 192] (win p32_32 0 12) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_32 : [[20, 40, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_32) (n:=12) (by decide +kernel) block3220_32_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_32Unit : (win reps3 32 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 32 1 = [[20, 40, 192]] by decide +kernel]
  exact head3220_32
theorem block3220_33_0_11 : part kit data 2 2 0 [20, 192, 264] (win p32_33 0 11) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_33 : [[20, 192, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_33) (n:=11) (by decide +kernel) block3220_33_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_33Unit : (win reps3 33 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 33 1 = [[20, 192, 264]] by decide +kernel]
  exact head3220_33
theorem block3220_34_0_7 : part kit data 2 2 0 [48, 192, 260] (win p32_34 0 7) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_34 : [[48, 192, 260]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_34) (n:=7) (by decide +kernel) block3220_34_0_7) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_34Unit : (win reps3 34 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 34 1 = [[48, 192, 260]] by decide +kernel]
  exact head3220_34

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY9

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY9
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
theorem book3220Join_6_8 : (win reps3 6 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=6) (n:=1) (m:=1) head3220_6Unit head3220_7Unit
theorem book3220Join_4_8 : (win reps3 4 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=4) (n:=2) (m:=2) book3220Join_4_6 book3220Join_6_8
theorem book3220Join_0_8 : (win reps3 0 8).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=0) (n:=4) (m:=4) book3220Join_0_4 book3220Join_4_8
theorem book3220Join_8_10 : (win reps3 8 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=8) (n:=1) (m:=1) head3220_8Unit head3220_9Unit
theorem book3220Join_10_12 : (win reps3 10 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=10) (n:=1) (m:=1) head3220_10Unit head3220_11Unit
theorem book3220Join_8_12 : (win reps3 8 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=8) (n:=2) (m:=2) book3220Join_8_10 book3220Join_10_12
theorem book3220Join_12_14 : (win reps3 12 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=12) (n:=1) (m:=1) head3220_12Unit head3220_13Unit
theorem book3220Join_15_17 : (win reps3 15 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=15) (n:=1) (m:=1) head3220_15Unit head3220_16Unit
theorem book3220Join_14_17 : (win reps3 14 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=14) (n:=1) (m:=2) head3220_14Unit book3220Join_15_17
theorem book3220Join_12_17 : (win reps3 12 5).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=12) (n:=2) (m:=3) book3220Join_12_14 book3220Join_14_17
theorem book3220Join_8_17 : (win reps3 8 9).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=8) (n:=4) (m:=5) book3220Join_8_12 book3220Join_12_17
theorem book3220Join_0_17 : (win reps3 0 17).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=0) (n:=8) (m:=9) book3220Join_0_8 book3220Join_8_17
theorem book3220Join_17_19 : (win reps3 17 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=17) (n:=1) (m:=1) head3220_17Unit head3220_18Unit
theorem book3220Join_19_21 : (win reps3 19 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=19) (n:=1) (m:=1) head3220_19Unit head3220_20Unit
theorem book3220Join_17_21 : (win reps3 17 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=17) (n:=2) (m:=2) book3220Join_17_19 book3220Join_19_21
theorem book3220Join_21_23 : (win reps3 21 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=21) (n:=1) (m:=1) head3220_21Unit head3220_22Unit
theorem book3220Join_24_26 : (win reps3 24 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=24) (n:=1) (m:=1) head3220_24Unit head3220_25Unit
theorem book3220Join_23_26 : (win reps3 23 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=23) (n:=1) (m:=2) head3220_23Unit book3220Join_24_26
theorem book3220Join_21_26 : (win reps3 21 5).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=21) (n:=2) (m:=3) book3220Join_21_23 book3220Join_23_26
theorem book3220Join_17_26 : (win reps3 17 9).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=17) (n:=4) (m:=5) book3220Join_17_21 book3220Join_21_26
theorem book3220Join_26_28 : (win reps3 26 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=26) (n:=1) (m:=1) head3220_26Unit head3220_27Unit
theorem book3220Join_28_30 : (win reps3 28 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=28) (n:=1) (m:=1) head3220_28Unit head3220_29Unit
theorem book3220Join_26_30 : (win reps3 26 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=26) (n:=2) (m:=2) book3220Join_26_28 book3220Join_28_30
theorem book3220Join_30_32 : (win reps3 30 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=30) (n:=1) (m:=1) head3220_30Unit head3220_31Unit
theorem book3220Join_33_35 : (win reps3 33 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=33) (n:=1) (m:=1) head3220_33Unit head3220_34Unit
theorem book3220Join_32_35 : (win reps3 32 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=32) (n:=1) (m:=2) head3220_32Unit book3220Join_33_35
theorem book3220Join_30_35 : (win reps3 30 5).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=30) (n:=2) (m:=3) book3220Join_30_32 book3220Join_32_35
theorem book3220Join_26_35 : (win reps3 26 9).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=26) (n:=4) (m:=5) book3220Join_26_30 book3220Join_30_35
theorem book3220Join_17_35 : (win reps3 17 18).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=17) (n:=9) (m:=9) book3220Join_17_26 book3220Join_26_35
theorem book3220Join_0_35 : (win reps3 0 35).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=0) (n:=17) (m:=18) book3220Join_0_17 book3220Join_17_35
theorem book3220 : (kit.heads 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  endAll (xs:=reps3) (n:=35) (by decide +kernel) book3220Join_0_35

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY9

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY9
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_0_0_11 : part kit data 2 1 1 [5, 10, 48] (win p32_0 0 11) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_0 : [[5, 10, 48]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_0) (n:=11) (by decide +kernel) block3211_0_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_0Unit : (win reps3 0 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 0 1 = [[5, 10, 48]] by decide +kernel]
  exact head3211_0
theorem block3211_1_0_12 : part kit data 2 1 1 [5, 18, 40] (win p32_1 0 12) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_1 : [[5, 18, 40]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_1) (n:=12) (by decide +kernel) block3211_1_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_1Unit : (win reps3 1 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 1 1 = [[5, 18, 40]] by decide +kernel]
  exact head3211_1
theorem block3211_2_0_13 : part kit data 2 1 1 [5, 18, 72] (win p32_2 0 13) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_2 : [[5, 18, 72]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_2) (n:=13) (by decide +kernel) block3211_2_0_13) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_2Unit : (win reps3 2 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 2 1 = [[5, 18, 72]] by decide +kernel]
  exact head3211_2
theorem block3211_3_0_11 : part kit data 2 1 1 [5, 18, 192] (win p32_3 0 11) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_3 : [[5, 18, 192]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_3) (n:=11) (by decide +kernel) block3211_3_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_3Unit : (win reps3 3 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 3 1 = [[5, 18, 192]] by decide +kernel]
  exact head3211_3
theorem block3211_4_0_12 : part kit data 2 1 1 [5, 18, 264] (win p32_4 0 12) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_4 : [[5, 18, 264]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_4) (n:=12) (by decide +kernel) block3211_4_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_4Unit : (win reps3 4 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 4 1 = [[5, 18, 264]] by decide +kernel]
  exact head3211_4
theorem block3211_5_0_13 : part kit data 2 1 1 [5, 34, 72] (win p32_5 0 13) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_5 : [[5, 34, 72]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_5) (n:=13) (by decide +kernel) block3211_5_0_13) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_5Unit : (win reps3 5 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 5 1 = [[5, 34, 72]] by decide +kernel]
  exact head3211_5
theorem block3211_6_0_12 : part kit data 2 1 1 [5, 34, 192] (win p32_6 0 12) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_6 : [[5, 34, 192]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_6) (n:=12) (by decide +kernel) block3211_6_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_6Unit : (win reps3 6 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 6 1 = [[5, 34, 192]] by decide +kernel]
  exact head3211_6
theorem block3211_7_0_10 : part kit data 2 1 1 [5, 34, 264] (win p32_7 0 10) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_7 : [[5, 34, 264]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_7) (n:=10) (by decide +kernel) block3211_7_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_7Unit : (win reps3 7 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 7 1 = [[5, 34, 264]] by decide +kernel]
  exact head3211_7

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY9

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY9
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_8_0_11 : part kit data 2 1 1 [5, 40, 192] (win p32_8 0 11) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_8 : [[5, 40, 192]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_8) (n:=11) (by decide +kernel) block3211_8_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_8Unit : (win reps3 8 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 8 1 = [[5, 40, 192]] by decide +kernel]
  exact head3211_8
theorem block3211_9_0_11 : part kit data 2 1 1 [5, 48, 192] (win p32_9 0 11) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_9 : [[5, 48, 192]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_9) (n:=11) (by decide +kernel) block3211_9_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_9Unit : (win reps3 9 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 9 1 = [[5, 48, 192]] by decide +kernel]
  exact head3211_9
theorem block3211_10_0_13 : part kit data 2 1 1 [5, 48, 264] (win p32_10 0 13) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_10 : [[5, 48, 264]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_10) (n:=13) (by decide +kernel) block3211_10_0_13) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_10Unit : (win reps3 10 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 10 1 = [[5, 48, 264]] by decide +kernel]
  exact head3211_10
theorem block3211_11_0_12 : part kit data 2 1 1 [12, 17, 34] (win p32_11 0 12) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_11 : [[12, 17, 34]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_11) (n:=12) (by decide +kernel) block3211_11_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_11Unit : (win reps3 11 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 11 1 = [[12, 17, 34]] by decide +kernel]
  exact head3211_11
theorem block3211_12_0_10 : part kit data 2 1 1 [12, 17, 66] (win p32_12 0 10) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_12 : [[12, 17, 66]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_12) (n:=10) (by decide +kernel) block3211_12_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_12Unit : (win reps3 12 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 12 1 = [[12, 17, 66]] by decide +kernel]
  exact head3211_12
theorem block3211_13_0_12 : part kit data 2 1 1 [12, 17, 130] (win p32_13 0 12) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_13 : [[12, 17, 130]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_13) (n:=12) (by decide +kernel) block3211_13_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_13Unit : (win reps3 13 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 13 1 = [[12, 17, 130]] by decide +kernel]
  exact head3211_13
theorem block3211_14_0_8 : part kit data 2 1 1 [12, 17, 192] (win p32_14 0 8) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_14 : [[12, 17, 192]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_14) (n:=8) (by decide +kernel) block3211_14_0_8) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_14Unit : (win reps3 14 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 14 1 = [[12, 17, 192]] by decide +kernel]
  exact head3211_14
theorem block3211_15_0_10 : part kit data 2 1 1 [12, 48, 192] (win p32_15 0 10) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_15 : [[12, 48, 192]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_15) (n:=10) (by decide +kernel) block3211_15_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_15Unit : (win reps3 15 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 15 1 = [[12, 48, 192]] by decide +kernel]
  exact head3211_15

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY9
