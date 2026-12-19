module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY3G0
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY3G3
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY3G7
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_24_0_13 : part kit data 2 2 0 [10, 192, 288] (win p32_24 0 13) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_24 : [[10, 192, 288]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_24) (n:=13) (by decide +kernel) block3220_24_0_13) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_24Unit : (win reps3 24 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 24 1 = [[10, 192, 288]] by decide +kernel]
  exact head3220_24
theorem block3220_25_0_15 : part kit data 2 2 0 [40, 192, 272] (win p32_25 0 15) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_25 : [[40, 192, 272]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_25) (n:=15) (by decide +kernel) block3220_25_0_15) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_25Unit : (win reps3 25 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 25 1 = [[40, 192, 272]] by decide +kernel]
  exact head3220_25

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY3

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY3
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
theorem book3220Join_17_19 : (win reps3 17 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=17) (n:=1) (m:=1) head3220_17Unit head3220_18Unit
theorem book3220Join_16_19 : (win reps3 16 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=16) (n:=1) (m:=2) head3220_16Unit book3220Join_17_19
theorem book3220Join_13_19 : (win reps3 13 6).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=13) (n:=3) (m:=3) book3220Join_13_16 book3220Join_16_19
theorem book3220Join_20_22 : (win reps3 20 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=20) (n:=1) (m:=1) head3220_20Unit head3220_21Unit
theorem book3220Join_19_22 : (win reps3 19 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=19) (n:=1) (m:=2) head3220_19Unit book3220Join_20_22
theorem book3220Join_22_24 : (win reps3 22 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=22) (n:=1) (m:=1) head3220_22Unit head3220_23Unit
theorem book3220Join_24_26 : (win reps3 24 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=24) (n:=1) (m:=1) head3220_24Unit head3220_25Unit
theorem book3220Join_22_26 : (win reps3 22 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=22) (n:=2) (m:=2) book3220Join_22_24 book3220Join_24_26
theorem book3220Join_19_26 : (win reps3 19 7).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=19) (n:=3) (m:=4) book3220Join_19_22 book3220Join_22_26
theorem book3220Join_13_26 : (win reps3 13 13).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=13) (n:=6) (m:=7) book3220Join_13_19 book3220Join_19_26
theorem book3220Join_0_26 : (win reps3 0 26).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=0) (n:=13) (m:=13) book3220Join_0_13 book3220Join_13_26
theorem book3220 : (kit.heads 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  endAll (xs:=reps3) (n:=26) (by decide +kernel) book3220Join_0_26

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY3

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_0_0_13 : part kit data 2 1 1 [3, 12, 144] (win p32_0 0 13) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_0 : [[3, 12, 144]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_0) (n:=13) (by decide +kernel) block3211_0_0_13) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_0Unit : (win reps3 0 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 0 1 = [[3, 12, 144]] by decide +kernel]
  exact head3211_0
theorem block3211_1_0_12 : part kit data 2 1 1 [3, 12, 192] (win p32_1 0 12) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_1 : [[3, 12, 192]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_1) (n:=12) (by decide +kernel) block3211_1_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_1Unit : (win reps3 1 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 1 1 = [[3, 12, 192]] by decide +kernel]
  exact head3211_1
theorem block3211_2_0_12 : part kit data 2 1 1 [3, 12, 272] (win p32_2 0 12) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_2 : [[3, 12, 272]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_2) (n:=12) (by decide +kernel) block3211_2_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_2Unit : (win reps3 2 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 2 1 = [[3, 12, 272]] by decide +kernel]
  exact head3211_2
theorem block3211_3_0_9 : part kit data 2 1 1 [3, 12, 288] (win p32_3 0 9) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_3 : [[3, 12, 288]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_3) (n:=9) (by decide +kernel) block3211_3_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_3Unit : (win reps3 3 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 3 1 = [[3, 12, 288]] by decide +kernel]
  exact head3211_3
theorem block3211_4_0_10 : part kit data 2 1 1 [3, 40, 144] (win p32_4 0 10) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_4 : [[3, 40, 144]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_4) (n:=10) (by decide +kernel) block3211_4_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_4Unit : (win reps3 4 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 4 1 = [[3, 40, 144]] by decide +kernel]
  exact head3211_4
theorem block3211_5_0_13 : part kit data 2 1 1 [3, 40, 192] (win p32_5 0 13) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_5 : [[3, 40, 192]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_5) (n:=13) (by decide +kernel) block3211_5_0_13) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_5Unit : (win reps3 5 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 5 1 = [[3, 40, 192]] by decide +kernel]
  exact head3211_5
theorem block3211_6_0_10 : part kit data 2 1 1 [3, 72, 272] (win p32_6 0 10) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_6 : [[3, 72, 272]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_6) (n:=10) (by decide +kernel) block3211_6_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_6Unit : (win reps3 6 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 6 1 = [[3, 72, 272]] by decide +kernel]
  exact head3211_6
theorem block3211_7_0_11 : part kit data 2 1 1 [3, 72, 288] (win p32_7 0 11) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_7 : [[3, 72, 288]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_7) (n:=11) (by decide +kernel) block3211_7_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_7Unit : (win reps3 7 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 7 1 = [[3, 72, 288]] by decide +kernel]
  exact head3211_7

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY3

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_8_0_12 : part kit data 2 1 1 [10, 20, 33] (win p32_8 0 12) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_8 : [[10, 20, 33]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_8) (n:=12) (by decide +kernel) block3211_8_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_8Unit : (win reps3 8 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 8 1 = [[10, 20, 33]] by decide +kernel]
  exact head3211_8
theorem block3211_9_0_14 : part kit data 2 1 1 [10, 20, 65] (win p32_9 0 14) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_9 : [[10, 20, 65]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_9) (n:=14) (by decide +kernel) block3211_9_0_14) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_9Unit : (win reps3 9 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 9 1 = [[10, 20, 65]] by decide +kernel]
  exact head3211_9
theorem block3211_10_0_12 : part kit data 2 1 1 [10, 20, 192] (win p32_10 0 12) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_10 : [[10, 20, 192]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_10) (n:=12) (by decide +kernel) block3211_10_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_10Unit : (win reps3 10 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 10 1 = [[10, 20, 192]] by decide +kernel]
  exact head3211_10
theorem block3211_11_0_15 : part kit data 2 1 1 [10, 20, 288] (win p32_11 0 15) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_11 : [[10, 20, 288]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_11) (n:=15) (by decide +kernel) block3211_11_0_15) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_11Unit : (win reps3 11 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 11 1 = [[10, 20, 288]] by decide +kernel]
  exact head3211_11
theorem block3211_12_0_11 : part kit data 2 1 1 [10, 33, 144] (win p32_12 0 11) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_12 : [[10, 33, 144]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_12) (n:=11) (by decide +kernel) block3211_12_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_12Unit : (win reps3 12 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 12 1 = [[10, 33, 144]] by decide +kernel]
  exact head3211_12
theorem block3211_13_0_12 : part kit data 2 1 1 [10, 33, 192] (win p32_13 0 12) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_13 : [[10, 33, 192]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_13) (n:=12) (by decide +kernel) block3211_13_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_13Unit : (win reps3 13 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 13 1 = [[10, 33, 192]] by decide +kernel]
  exact head3211_13
theorem block3211_14_0_15 : part kit data 2 1 1 [10, 36, 65] (win p32_14 0 15) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_14 : [[10, 36, 65]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_14) (n:=15) (by decide +kernel) block3211_14_0_15) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_14Unit : (win reps3 14 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 14 1 = [[10, 36, 65]] by decide +kernel]
  exact head3211_14
theorem block3211_15_0_16 : part kit data 2 1 1 [10, 36, 144] (win p32_15 0 16) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_15 : [[10, 36, 144]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_15) (n:=16) (by decide +kernel) block3211_15_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_15Unit : (win reps3 15 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 15 1 = [[10, 36, 144]] by decide +kernel]
  exact head3211_15

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY3
