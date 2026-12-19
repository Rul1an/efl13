module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY3G2
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY3G10
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section
set_option Elab.async false

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4300_0_0_10 : part kit data 3 0 0 [5, 10, 48, 192] (win p43_0 0 10) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_0 : [[5, 10, 48, 192]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_0) (n:=10) (by decide +kernel) block4300_0_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_0Unit : (win reps4 0 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 0 1 = [[5, 10, 48, 192]] by decide +kernel]
  exact head4300_0
theorem block4300_1_0_10 : part kit data 3 0 0 [5, 10, 80, 160] (win p43_1 0 10) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_1 : [[5, 10, 80, 160]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_1) (n:=10) (by decide +kernel) block4300_1_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_1Unit : (win reps4 1 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 1 1 = [[5, 10, 80, 160]] by decide +kernel]
  exact head4300_1
theorem block4300_2_0_9 : part kit data 3 0 0 [5, 18, 40, 192] (win p43_2 0 9) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_2 : [[5, 18, 40, 192]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_2) (n:=9) (by decide +kernel) block4300_2_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_2Unit : (win reps4 2 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 2 1 = [[5, 18, 40, 192]] by decide +kernel]
  exact head4300_2
theorem block4300_3_0_10 : part kit data 3 0 0 [5, 18, 160, 264] (win p43_3 0 10) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_3 : [[5, 18, 160, 264]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_3) (n:=10) (by decide +kernel) block4300_3_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_3Unit : (win reps4 3 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 3 1 = [[5, 18, 160, 264]] by decide +kernel]
  exact head4300_3
theorem block4300_4_0_10 : part kit data 3 0 0 [5, 18, 192, 264] (win p43_4 0 10) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_4 : [[5, 18, 192, 264]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_4) (n:=10) (by decide +kernel) block4300_4_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_4Unit : (win reps4 4 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 4 1 = [[5, 18, 192, 264]] by decide +kernel]
  exact head4300_4
theorem block4300_5_0_9 : part kit data 3 0 0 [5, 24, 34, 192] (win p43_5 0 9) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_5 : [[5, 24, 34, 192]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_5) (n:=9) (by decide +kernel) block4300_5_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_5Unit : (win reps4 5 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 5 1 = [[5, 24, 34, 192]] by decide +kernel]
  exact head4300_5
theorem block4300_6_0_9 : part kit data 3 0 0 [5, 24, 66, 160] (win p43_6 0 9) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_6 : [[5, 24, 66, 160]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_6) (n:=9) (by decide +kernel) block4300_6_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_6Unit : (win reps4 6 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 6 1 = [[5, 24, 66, 160]] by decide +kernel]
  exact head4300_6
theorem block4300_7_0_10 : part kit data 3 0 0 [5, 24, 160, 258] (win p43_7 0 10) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_7 : [[5, 24, 160, 258]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_7) (n:=10) (by decide +kernel) block4300_7_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_7Unit : (win reps4 7 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 7 1 = [[5, 24, 160, 258]] by decide +kernel]
  exact head4300_7

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4300_8_0_10 : part kit data 3 0 0 [5, 24, 192, 258] (win p43_8 0 10) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_8 : [[5, 24, 192, 258]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_8) (n:=10) (by decide +kernel) block4300_8_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_8Unit : (win reps4 8 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 8 1 = [[5, 24, 192, 258]] by decide +kernel]
  exact head4300_8
theorem block4300_9_0_11 : part kit data 3 0 0 [5, 48, 66, 136] (win p43_9 0 11) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_9 : [[5, 48, 66, 136]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_9) (n:=11) (by decide +kernel) block4300_9_0_11) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_9Unit : (win reps4 9 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 9 1 = [[5, 48, 66, 136]] by decide +kernel]
  exact head4300_9
theorem block4300_10_0_10 : part kit data 3 0 0 [5, 48, 66, 264] (win p43_10 0 10) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_10 : [[5, 48, 66, 264]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_10) (n:=10) (by decide +kernel) block4300_10_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_10Unit : (win reps4 10 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 10 1 = [[5, 48, 66, 264]] by decide +kernel]
  exact head4300_10
theorem block4300_11_0_10 : part kit data 3 0 0 [5, 48, 192, 258] (win p43_11 0 10) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_11 : [[5, 48, 192, 258]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_11) (n:=10) (by decide +kernel) block4300_11_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_11Unit : (win reps4 11 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 11 1 = [[5, 48, 192, 258]] by decide +kernel]
  exact head4300_11
theorem block4300_12_0_9 : part kit data 3 0 0 [5, 66, 160, 264] (win p43_12 0 9) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_12 : [[5, 66, 160, 264]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_12) (n:=9) (by decide +kernel) block4300_12_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_12Unit : (win reps4 12 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 12 1 = [[5, 66, 160, 264]] by decide +kernel]
  exact head4300_12
theorem block4300_13_0_9 : part kit data 3 0 0 [5, 80, 160, 258] (win p43_13 0 9) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_13 : [[5, 80, 160, 258]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_13) (n:=9) (by decide +kernel) block4300_13_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_13Unit : (win reps4 13 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 13 1 = [[5, 80, 160, 258]] by decide +kernel]
  exact head4300_13
theorem block4300_14_0_10 : part kit data 3 0 0 [17, 34, 132, 264] (win p43_14 0 10) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_14 : [[17, 34, 132, 264]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_14) (n:=10) (by decide +kernel) block4300_14_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_14Unit : (win reps4 14 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 14 1 = [[17, 34, 132, 264]] by decide +kernel]
  exact head4300_14
theorem block4300_15_0_10 : part kit data 3 0 0 [17, 34, 192, 260] (win p43_15 0 10) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_15 : [[17, 34, 192, 260]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_15) (n:=10) (by decide +kernel) block4300_15_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_15Unit : (win reps4 15 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 15 1 = [[17, 34, 192, 260]] by decide +kernel]
  exact head4300_15

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4300_16_0_9 : part kit data 3 0 0 [17, 36, 66, 136] (win p43_16 0 9) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_16 : [[17, 36, 66, 136]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_16) (n:=9) (by decide +kernel) block4300_16_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_16Unit : (win reps4 16 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 16 1 = [[17, 36, 66, 136]] by decide +kernel]
  exact head4300_16
theorem block4300_17_0_10 : part kit data 3 0 0 [17, 36, 66, 264] (win p43_17 0 10) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_17 : [[17, 36, 66, 264]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_17) (n:=10) (by decide +kernel) block4300_17_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_17Unit : (win reps4 17 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 17 1 = [[17, 36, 66, 264]] by decide +kernel]
  exact head4300_17
theorem block4300_18_0_10 : part kit data 3 0 0 [17, 36, 192, 258] (win p43_18 0 10) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_18 : [[17, 36, 192, 258]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_18) (n:=10) (by decide +kernel) block4300_18_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_18Unit : (win reps4 18 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 18 1 = [[17, 36, 192, 258]] by decide +kernel]
  exact head4300_18
theorem block4300_19_0_10 : part kit data 3 0 0 [17, 66, 132, 264] (win p43_19 0 10) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_19 : [[17, 66, 132, 264]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_19) (n:=10) (by decide +kernel) block4300_19_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_19Unit : (win reps4 19 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 19 1 = [[17, 66, 132, 264]] by decide +kernel]
  exact head4300_19
theorem block4300_20_0_9 : part kit data 3 0 0 [17, 66, 160, 260] (win p43_20 0 9) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_20 : [[17, 66, 160, 260]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_20) (n:=9) (by decide +kernel) block4300_20_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_20Unit : (win reps4 20 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 20 1 = [[17, 66, 160, 260]] by decide +kernel]
  exact head4300_20
theorem block4300_21_0_10 : part kit data 3 0 0 [20, 33, 66, 136] (win p43_21 0 10) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_21 : [[20, 33, 66, 136]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_21) (n:=10) (by decide +kernel) block4300_21_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_21Unit : (win reps4 21 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 21 1 = [[20, 33, 66, 136]] by decide +kernel]
  exact head4300_21
theorem block4300_22_0_10 : part kit data 3 0 0 [20, 33, 66, 264] (win p43_22 0 10) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_22 : [[20, 33, 66, 264]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_22) (n:=10) (by decide +kernel) block4300_22_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_22Unit : (win reps4 22 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 22 1 = [[20, 33, 66, 264]] by decide +kernel]
  exact head4300_22
theorem block4300_23_0_10 : part kit data 3 0 0 [20, 33, 192, 258] (win p43_23 0 10) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_23 : [[20, 33, 192, 258]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_23) (n:=10) (by decide +kernel) block4300_23_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_23Unit : (win reps4 23 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 23 1 = [[20, 33, 192, 258]] by decide +kernel]
  exact head4300_23

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4300_24_0_11 : part kit data 3 0 0 [20, 65, 136, 258] (win p43_24 0 11) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_24 : [[20, 65, 136, 258]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_24) (n:=11) (by decide +kernel) block4300_24_0_11) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_24Unit : (win reps4 24 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 24 1 = [[20, 65, 136, 258]] by decide +kernel]
  exact head4300_24
theorem block4300_25_0_11 : part kit data 3 0 0 [20, 65, 160, 258] (win p43_25 0 11) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_25 : [[20, 65, 160, 258]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_25) (n:=11) (by decide +kernel) block4300_25_0_11) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_25Unit : (win reps4 25 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 25 1 = [[20, 65, 160, 258]] by decide +kernel]
  exact head4300_25
theorem block4300_26_0_10 : part kit data 3 0 0 [20, 65, 160, 264] (win p43_26 0 10) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_26 : [[20, 65, 160, 264]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_26) (n:=10) (by decide +kernel) block4300_26_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_26Unit : (win reps4 26 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 26 1 = [[20, 65, 160, 264]] by decide +kernel]
  exact head4300_26
theorem block4300_27_0_10 : part kit data 3 0 0 [48, 65, 132, 258] (win p43_27 0 10) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_27 : [[48, 65, 132, 258]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_27) (n:=10) (by decide +kernel) block4300_27_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_27Unit : (win reps4 27 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 27 1 = [[48, 65, 132, 258]] by decide +kernel]
  exact head4300_27

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book4300Join_1_3 : (win reps4 1 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head4300_1Unit head4300_2Unit
theorem book4300Join_0_3 : (win reps4 0 3).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head4300_0Unit book4300Join_1_3
theorem book4300Join_3_5 : (win reps4 3 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=3) (n:=1) (m:=1) head4300_3Unit head4300_4Unit
theorem book4300Join_5_7 : (win reps4 5 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=5) (n:=1) (m:=1) head4300_5Unit head4300_6Unit
theorem book4300Join_3_7 : (win reps4 3 4).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=3) (n:=2) (m:=2) book4300Join_3_5 book4300Join_5_7
theorem book4300Join_0_7 : (win reps4 0 7).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=0) (n:=3) (m:=4) book4300Join_0_3 book4300Join_3_7
theorem book4300Join_8_10 : (win reps4 8 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=8) (n:=1) (m:=1) head4300_8Unit head4300_9Unit
theorem book4300Join_7_10 : (win reps4 7 3).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=7) (n:=1) (m:=2) head4300_7Unit book4300Join_8_10
theorem book4300Join_10_12 : (win reps4 10 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=10) (n:=1) (m:=1) head4300_10Unit head4300_11Unit
theorem book4300Join_12_14 : (win reps4 12 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=12) (n:=1) (m:=1) head4300_12Unit head4300_13Unit
theorem book4300Join_10_14 : (win reps4 10 4).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=10) (n:=2) (m:=2) book4300Join_10_12 book4300Join_12_14
theorem book4300Join_7_14 : (win reps4 7 7).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=7) (n:=3) (m:=4) book4300Join_7_10 book4300Join_10_14
theorem book4300Join_0_14 : (win reps4 0 14).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=0) (n:=7) (m:=7) book4300Join_0_7 book4300Join_7_14
theorem book4300Join_15_17 : (win reps4 15 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=15) (n:=1) (m:=1) head4300_15Unit head4300_16Unit
theorem book4300Join_14_17 : (win reps4 14 3).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=14) (n:=1) (m:=2) head4300_14Unit book4300Join_15_17
theorem book4300Join_17_19 : (win reps4 17 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=17) (n:=1) (m:=1) head4300_17Unit head4300_18Unit
theorem book4300Join_19_21 : (win reps4 19 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=19) (n:=1) (m:=1) head4300_19Unit head4300_20Unit
theorem book4300Join_17_21 : (win reps4 17 4).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=17) (n:=2) (m:=2) book4300Join_17_19 book4300Join_19_21
theorem book4300Join_14_21 : (win reps4 14 7).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=14) (n:=3) (m:=4) book4300Join_14_17 book4300Join_17_21
theorem book4300Join_22_24 : (win reps4 22 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=22) (n:=1) (m:=1) head4300_22Unit head4300_23Unit
theorem book4300Join_21_24 : (win reps4 21 3).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=21) (n:=1) (m:=2) head4300_21Unit book4300Join_22_24
theorem book4300Join_24_26 : (win reps4 24 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=24) (n:=1) (m:=1) head4300_24Unit head4300_25Unit
theorem book4300Join_26_28 : (win reps4 26 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=26) (n:=1) (m:=1) head4300_26Unit head4300_27Unit
theorem book4300Join_24_28 : (win reps4 24 4).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=24) (n:=2) (m:=2) book4300Join_24_26 book4300Join_26_28
theorem book4300Join_21_28 : (win reps4 21 7).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=21) (n:=3) (m:=4) book4300Join_21_24 book4300Join_24_28
theorem book4300Join_14_28 : (win reps4 14 14).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=14) (n:=7) (m:=7) book4300Join_14_21 book4300Join_21_28
theorem book4300Join_0_28 : (win reps4 0 28).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=0) (n:=14) (m:=14) book4300Join_0_14 book4300Join_14_28
theorem book4300 : (kit.heads 4).all (rowCheck kit data bundle 4 3 0 0) = true :=
  endAll (xs:=reps4) (n:=28) (by decide +kernel) book4300Join_0_28

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4210_0_0_10 : part kit data 2 1 0 [5, 10, 48, 192] (win p42_0 0 10) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_0 : [[5, 10, 48, 192]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_0) (n:=10) (by decide +kernel) block4210_0_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_0Unit : (win reps4 0 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 0 1 = [[5, 10, 48, 192]] by decide +kernel]
  exact head4210_0
theorem block4210_1_0_11 : part kit data 2 1 0 [5, 10, 80, 160] (win p42_1 0 11) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_1 : [[5, 10, 80, 160]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_1) (n:=11) (by decide +kernel) block4210_1_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_1Unit : (win reps4 1 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 1 1 = [[5, 10, 80, 160]] by decide +kernel]
  exact head4210_1
theorem block4210_2_0_10 : part kit data 2 1 0 [5, 18, 40, 192] (win p42_2 0 10) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_2 : [[5, 18, 40, 192]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_2) (n:=10) (by decide +kernel) block4210_2_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_2Unit : (win reps4 2 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 2 1 = [[5, 18, 40, 192]] by decide +kernel]
  exact head4210_2
theorem block4210_3_0_10 : part kit data 2 1 0 [5, 18, 160, 264] (win p42_3 0 10) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_3 : [[5, 18, 160, 264]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_3) (n:=10) (by decide +kernel) block4210_3_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_3Unit : (win reps4 3 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 3 1 = [[5, 18, 160, 264]] by decide +kernel]
  exact head4210_3
theorem block4210_4_0_14 : part kit data 2 1 0 [5, 18, 192, 264] (win p42_4 0 14) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_4 : [[5, 18, 192, 264]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_4) (n:=14) (by decide +kernel) block4210_4_0_14) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_4Unit : (win reps4 4 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 4 1 = [[5, 18, 192, 264]] by decide +kernel]
  exact head4210_4
theorem block4210_5_0_11 : part kit data 2 1 0 [5, 24, 34, 192] (win p42_5 0 11) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_5 : [[5, 24, 34, 192]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_5) (n:=11) (by decide +kernel) block4210_5_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_5Unit : (win reps4 5 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 5 1 = [[5, 24, 34, 192]] by decide +kernel]
  exact head4210_5
theorem block4210_6_0_10 : part kit data 2 1 0 [5, 24, 66, 160] (win p42_6 0 10) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_6 : [[5, 24, 66, 160]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_6) (n:=10) (by decide +kernel) block4210_6_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_6Unit : (win reps4 6 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 6 1 = [[5, 24, 66, 160]] by decide +kernel]
  exact head4210_6
theorem block4210_7_0_11 : part kit data 2 1 0 [5, 24, 160, 258] (win p42_7 0 11) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_7 : [[5, 24, 160, 258]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_7) (n:=11) (by decide +kernel) block4210_7_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_7Unit : (win reps4 7 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 7 1 = [[5, 24, 160, 258]] by decide +kernel]
  exact head4210_7

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4210_8_0_12 : part kit data 2 1 0 [5, 24, 192, 258] (win p42_8 0 12) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_8 : [[5, 24, 192, 258]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_8) (n:=12) (by decide +kernel) block4210_8_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_8Unit : (win reps4 8 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 8 1 = [[5, 24, 192, 258]] by decide +kernel]
  exact head4210_8
theorem block4210_9_0_11 : part kit data 2 1 0 [5, 48, 66, 136] (win p42_9 0 11) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_9 : [[5, 48, 66, 136]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_9) (n:=11) (by decide +kernel) block4210_9_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_9Unit : (win reps4 9 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 9 1 = [[5, 48, 66, 136]] by decide +kernel]
  exact head4210_9
theorem block4210_10_0_12 : part kit data 2 1 0 [5, 48, 66, 264] (win p42_10 0 12) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_10 : [[5, 48, 66, 264]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_10) (n:=12) (by decide +kernel) block4210_10_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_10Unit : (win reps4 10 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 10 1 = [[5, 48, 66, 264]] by decide +kernel]
  exact head4210_10
theorem block4210_11_0_11 : part kit data 2 1 0 [5, 48, 192, 258] (win p42_11 0 11) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_11 : [[5, 48, 192, 258]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_11) (n:=11) (by decide +kernel) block4210_11_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_11Unit : (win reps4 11 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 11 1 = [[5, 48, 192, 258]] by decide +kernel]
  exact head4210_11
theorem block4210_12_0_10 : part kit data 2 1 0 [5, 66, 160, 264] (win p42_12 0 10) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_12 : [[5, 66, 160, 264]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_12) (n:=10) (by decide +kernel) block4210_12_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_12Unit : (win reps4 12 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 12 1 = [[5, 66, 160, 264]] by decide +kernel]
  exact head4210_12
theorem block4210_13_0_10 : part kit data 2 1 0 [5, 80, 160, 258] (win p42_13 0 10) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_13 : [[5, 80, 160, 258]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_13) (n:=10) (by decide +kernel) block4210_13_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_13Unit : (win reps4 13 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 13 1 = [[5, 80, 160, 258]] by decide +kernel]
  exact head4210_13
theorem block4210_14_0_11 : part kit data 2 1 0 [17, 34, 132, 264] (win p42_14 0 11) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_14 : [[17, 34, 132, 264]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_14) (n:=11) (by decide +kernel) block4210_14_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_14Unit : (win reps4 14 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 14 1 = [[17, 34, 132, 264]] by decide +kernel]
  exact head4210_14
theorem block4210_15_0_10 : part kit data 2 1 0 [17, 34, 192, 260] (win p42_15 0 10) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_15 : [[17, 34, 192, 260]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_15) (n:=10) (by decide +kernel) block4210_15_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_15Unit : (win reps4 15 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 15 1 = [[17, 34, 192, 260]] by decide +kernel]
  exact head4210_15

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4210_16_0_10 : part kit data 2 1 0 [17, 36, 66, 136] (win p42_16 0 10) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_16 : [[17, 36, 66, 136]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_16) (n:=10) (by decide +kernel) block4210_16_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_16Unit : (win reps4 16 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 16 1 = [[17, 36, 66, 136]] by decide +kernel]
  exact head4210_16
theorem block4210_17_0_12 : part kit data 2 1 0 [17, 36, 66, 264] (win p42_17 0 12) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_17 : [[17, 36, 66, 264]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_17) (n:=12) (by decide +kernel) block4210_17_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_17Unit : (win reps4 17 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 17 1 = [[17, 36, 66, 264]] by decide +kernel]
  exact head4210_17
theorem block4210_18_0_9 : part kit data 2 1 0 [17, 36, 192, 258] (win p42_18 0 9) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_18 : [[17, 36, 192, 258]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_18) (n:=9) (by decide +kernel) block4210_18_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_18Unit : (win reps4 18 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 18 1 = [[17, 36, 192, 258]] by decide +kernel]
  exact head4210_18
theorem block4210_19_0_11 : part kit data 2 1 0 [17, 66, 132, 264] (win p42_19 0 11) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_19 : [[17, 66, 132, 264]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_19) (n:=11) (by decide +kernel) block4210_19_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_19Unit : (win reps4 19 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 19 1 = [[17, 66, 132, 264]] by decide +kernel]
  exact head4210_19
theorem block4210_20_0_11 : part kit data 2 1 0 [17, 66, 160, 260] (win p42_20 0 11) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_20 : [[17, 66, 160, 260]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_20) (n:=11) (by decide +kernel) block4210_20_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_20Unit : (win reps4 20 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 20 1 = [[17, 66, 160, 260]] by decide +kernel]
  exact head4210_20
theorem block4210_21_0_12 : part kit data 2 1 0 [20, 33, 66, 136] (win p42_21 0 12) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_21 : [[20, 33, 66, 136]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_21) (n:=12) (by decide +kernel) block4210_21_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_21Unit : (win reps4 21 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 21 1 = [[20, 33, 66, 136]] by decide +kernel]
  exact head4210_21
theorem block4210_22_0_10 : part kit data 2 1 0 [20, 33, 66, 264] (win p42_22 0 10) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_22 : [[20, 33, 66, 264]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_22) (n:=10) (by decide +kernel) block4210_22_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_22Unit : (win reps4 22 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 22 1 = [[20, 33, 66, 264]] by decide +kernel]
  exact head4210_22
theorem block4210_23_0_12 : part kit data 2 1 0 [20, 33, 192, 258] (win p42_23 0 12) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_23 : [[20, 33, 192, 258]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_23) (n:=12) (by decide +kernel) block4210_23_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_23Unit : (win reps4 23 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 23 1 = [[20, 33, 192, 258]] by decide +kernel]
  exact head4210_23

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4210_24_0_13 : part kit data 2 1 0 [20, 65, 136, 258] (win p42_24 0 13) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_24 : [[20, 65, 136, 258]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_24) (n:=13) (by decide +kernel) block4210_24_0_13) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_24Unit : (win reps4 24 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 24 1 = [[20, 65, 136, 258]] by decide +kernel]
  exact head4210_24
theorem block4210_25_0_11 : part kit data 2 1 0 [20, 65, 160, 258] (win p42_25 0 11) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_25 : [[20, 65, 160, 258]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_25) (n:=11) (by decide +kernel) block4210_25_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_25Unit : (win reps4 25 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 25 1 = [[20, 65, 160, 258]] by decide +kernel]
  exact head4210_25
theorem block4210_26_0_10 : part kit data 2 1 0 [20, 65, 160, 264] (win p42_26 0 10) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_26 : [[20, 65, 160, 264]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_26) (n:=10) (by decide +kernel) block4210_26_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_26Unit : (win reps4 26 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 26 1 = [[20, 65, 160, 264]] by decide +kernel]
  exact head4210_26
theorem block4210_27_0_11 : part kit data 2 1 0 [48, 65, 132, 258] (win p42_27 0 11) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_27 : [[48, 65, 132, 258]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_27) (n:=11) (by decide +kernel) block4210_27_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_27Unit : (win reps4 27 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 27 1 = [[48, 65, 132, 258]] by decide +kernel]
  exact head4210_27

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book4210Join_1_3 : (win reps4 1 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head4210_1Unit head4210_2Unit
theorem book4210Join_0_3 : (win reps4 0 3).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head4210_0Unit book4210Join_1_3
theorem book4210Join_3_5 : (win reps4 3 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=3) (n:=1) (m:=1) head4210_3Unit head4210_4Unit
theorem book4210Join_5_7 : (win reps4 5 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=5) (n:=1) (m:=1) head4210_5Unit head4210_6Unit
theorem book4210Join_3_7 : (win reps4 3 4).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=3) (n:=2) (m:=2) book4210Join_3_5 book4210Join_5_7
theorem book4210Join_0_7 : (win reps4 0 7).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=0) (n:=3) (m:=4) book4210Join_0_3 book4210Join_3_7
theorem book4210Join_8_10 : (win reps4 8 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=8) (n:=1) (m:=1) head4210_8Unit head4210_9Unit
theorem book4210Join_7_10 : (win reps4 7 3).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=7) (n:=1) (m:=2) head4210_7Unit book4210Join_8_10
theorem book4210Join_10_12 : (win reps4 10 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=10) (n:=1) (m:=1) head4210_10Unit head4210_11Unit
theorem book4210Join_12_14 : (win reps4 12 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=12) (n:=1) (m:=1) head4210_12Unit head4210_13Unit
theorem book4210Join_10_14 : (win reps4 10 4).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=10) (n:=2) (m:=2) book4210Join_10_12 book4210Join_12_14
theorem book4210Join_7_14 : (win reps4 7 7).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=7) (n:=3) (m:=4) book4210Join_7_10 book4210Join_10_14
theorem book4210Join_0_14 : (win reps4 0 14).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=0) (n:=7) (m:=7) book4210Join_0_7 book4210Join_7_14
theorem book4210Join_15_17 : (win reps4 15 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=15) (n:=1) (m:=1) head4210_15Unit head4210_16Unit
theorem book4210Join_14_17 : (win reps4 14 3).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=14) (n:=1) (m:=2) head4210_14Unit book4210Join_15_17
theorem book4210Join_17_19 : (win reps4 17 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=17) (n:=1) (m:=1) head4210_17Unit head4210_18Unit
theorem book4210Join_19_21 : (win reps4 19 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=19) (n:=1) (m:=1) head4210_19Unit head4210_20Unit
theorem book4210Join_17_21 : (win reps4 17 4).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=17) (n:=2) (m:=2) book4210Join_17_19 book4210Join_19_21
theorem book4210Join_14_21 : (win reps4 14 7).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=14) (n:=3) (m:=4) book4210Join_14_17 book4210Join_17_21
theorem book4210Join_22_24 : (win reps4 22 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=22) (n:=1) (m:=1) head4210_22Unit head4210_23Unit
theorem book4210Join_21_24 : (win reps4 21 3).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=21) (n:=1) (m:=2) head4210_21Unit book4210Join_22_24
theorem book4210Join_24_26 : (win reps4 24 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=24) (n:=1) (m:=1) head4210_24Unit head4210_25Unit
theorem book4210Join_26_28 : (win reps4 26 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=26) (n:=1) (m:=1) head4210_26Unit head4210_27Unit
theorem book4210Join_24_28 : (win reps4 24 4).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=24) (n:=2) (m:=2) book4210Join_24_26 book4210Join_26_28
theorem book4210Join_21_28 : (win reps4 21 7).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=21) (n:=3) (m:=4) book4210Join_21_24 book4210Join_24_28
theorem book4210Join_14_28 : (win reps4 14 14).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=14) (n:=7) (m:=7) book4210Join_14_21 book4210Join_21_28
theorem book4210Join_0_28 : (win reps4 0 28).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=0) (n:=14) (m:=14) book4210Join_0_14 book4210Join_14_28
theorem book4210 : (kit.heads 4).all (rowCheck kit data bundle 4 2 1 0) = true :=
  endAll (xs:=reps4) (n:=28) (by decide +kernel) book4210Join_0_28

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4111_0_0_4 : part kit data 1 1 1 [5, 10, 48, 192] (win p41_0 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_0 : [[5, 10, 48, 192]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_0) (n:=4) (by decide +kernel) block4111_0_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_0Unit : (win reps4 0 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 0 1 = [[5, 10, 48, 192]] by decide +kernel]
  exact head4111_0
theorem block4111_1_0_5 : part kit data 1 1 1 [5, 10, 80, 160] (win p41_1 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_1 : [[5, 10, 80, 160]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_1) (n:=5) (by decide +kernel) block4111_1_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_1Unit : (win reps4 1 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 1 1 = [[5, 10, 80, 160]] by decide +kernel]
  exact head4111_1
theorem block4111_2_0_6 : part kit data 1 1 1 [5, 18, 40, 192] (win p41_2 0 6) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_2 : [[5, 18, 40, 192]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_2) (n:=6) (by decide +kernel) block4111_2_0_6) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_2Unit : (win reps4 2 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 2 1 = [[5, 18, 40, 192]] by decide +kernel]
  exact head4111_2
theorem block4111_3_0_4 : part kit data 1 1 1 [5, 18, 160, 264] (win p41_3 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_3 : [[5, 18, 160, 264]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_3) (n:=4) (by decide +kernel) block4111_3_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_3Unit : (win reps4 3 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 3 1 = [[5, 18, 160, 264]] by decide +kernel]
  exact head4111_3
theorem block4111_4_0_4 : part kit data 1 1 1 [5, 18, 192, 264] (win p41_4 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_4 : [[5, 18, 192, 264]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_4) (n:=4) (by decide +kernel) block4111_4_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_4Unit : (win reps4 4 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 4 1 = [[5, 18, 192, 264]] by decide +kernel]
  exact head4111_4
theorem block4111_5_0_4 : part kit data 1 1 1 [5, 24, 34, 192] (win p41_5 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_5 : [[5, 24, 34, 192]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_5) (n:=4) (by decide +kernel) block4111_5_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_5Unit : (win reps4 5 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 5 1 = [[5, 24, 34, 192]] by decide +kernel]
  exact head4111_5
theorem block4111_6_0_4 : part kit data 1 1 1 [5, 24, 66, 160] (win p41_6 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_6 : [[5, 24, 66, 160]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_6) (n:=4) (by decide +kernel) block4111_6_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_6Unit : (win reps4 6 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 6 1 = [[5, 24, 66, 160]] by decide +kernel]
  exact head4111_6
theorem block4111_7_0_4 : part kit data 1 1 1 [5, 24, 160, 258] (win p41_7 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_7 : [[5, 24, 160, 258]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_7) (n:=4) (by decide +kernel) block4111_7_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_7Unit : (win reps4 7 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 7 1 = [[5, 24, 160, 258]] by decide +kernel]
  exact head4111_7

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4111_8_0_5 : part kit data 1 1 1 [5, 24, 192, 258] (win p41_8 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_8 : [[5, 24, 192, 258]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_8) (n:=5) (by decide +kernel) block4111_8_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_8Unit : (win reps4 8 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 8 1 = [[5, 24, 192, 258]] by decide +kernel]
  exact head4111_8
theorem block4111_9_0_3 : part kit data 1 1 1 [5, 48, 66, 136] (win p41_9 0 3) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_9 : [[5, 48, 66, 136]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_9) (n:=3) (by decide +kernel) block4111_9_0_3) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_9Unit : (win reps4 9 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 9 1 = [[5, 48, 66, 136]] by decide +kernel]
  exact head4111_9
theorem block4111_10_0_5 : part kit data 1 1 1 [5, 48, 66, 264] (win p41_10 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_10 : [[5, 48, 66, 264]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_10) (n:=5) (by decide +kernel) block4111_10_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_10Unit : (win reps4 10 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 10 1 = [[5, 48, 66, 264]] by decide +kernel]
  exact head4111_10
theorem block4111_11_0_4 : part kit data 1 1 1 [5, 48, 192, 258] (win p41_11 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_11 : [[5, 48, 192, 258]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_11) (n:=4) (by decide +kernel) block4111_11_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_11Unit : (win reps4 11 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 11 1 = [[5, 48, 192, 258]] by decide +kernel]
  exact head4111_11
theorem block4111_12_0_4 : part kit data 1 1 1 [5, 66, 160, 264] (win p41_12 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_12 : [[5, 66, 160, 264]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_12) (n:=4) (by decide +kernel) block4111_12_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_12Unit : (win reps4 12 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 12 1 = [[5, 66, 160, 264]] by decide +kernel]
  exact head4111_12
theorem block4111_13_0_4 : part kit data 1 1 1 [5, 80, 160, 258] (win p41_13 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_13 : [[5, 80, 160, 258]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_13) (n:=4) (by decide +kernel) block4111_13_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_13Unit : (win reps4 13 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 13 1 = [[5, 80, 160, 258]] by decide +kernel]
  exact head4111_13
theorem block4111_14_0_5 : part kit data 1 1 1 [17, 34, 132, 264] (win p41_14 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_14 : [[17, 34, 132, 264]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_14) (n:=5) (by decide +kernel) block4111_14_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_14Unit : (win reps4 14 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 14 1 = [[17, 34, 132, 264]] by decide +kernel]
  exact head4111_14
theorem block4111_15_0_6 : part kit data 1 1 1 [17, 34, 192, 260] (win p41_15 0 6) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_15 : [[17, 34, 192, 260]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_15) (n:=6) (by decide +kernel) block4111_15_0_6) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_15Unit : (win reps4 15 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 15 1 = [[17, 34, 192, 260]] by decide +kernel]
  exact head4111_15

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4111_16_0_5 : part kit data 1 1 1 [17, 36, 66, 136] (win p41_16 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_16 : [[17, 36, 66, 136]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_16) (n:=5) (by decide +kernel) block4111_16_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_16Unit : (win reps4 16 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 16 1 = [[17, 36, 66, 136]] by decide +kernel]
  exact head4111_16
theorem block4111_17_0_5 : part kit data 1 1 1 [17, 36, 66, 264] (win p41_17 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_17 : [[17, 36, 66, 264]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_17) (n:=5) (by decide +kernel) block4111_17_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_17Unit : (win reps4 17 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 17 1 = [[17, 36, 66, 264]] by decide +kernel]
  exact head4111_17
theorem block4111_18_0_3 : part kit data 1 1 1 [17, 36, 192, 258] (win p41_18 0 3) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_18 : [[17, 36, 192, 258]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_18) (n:=3) (by decide +kernel) block4111_18_0_3) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_18Unit : (win reps4 18 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 18 1 = [[17, 36, 192, 258]] by decide +kernel]
  exact head4111_18
theorem block4111_19_0_6 : part kit data 1 1 1 [17, 66, 132, 264] (win p41_19 0 6) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_19 : [[17, 66, 132, 264]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_19) (n:=6) (by decide +kernel) block4111_19_0_6) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_19Unit : (win reps4 19 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 19 1 = [[17, 66, 132, 264]] by decide +kernel]
  exact head4111_19
theorem block4111_20_0_6 : part kit data 1 1 1 [17, 66, 160, 260] (win p41_20 0 6) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_20 : [[17, 66, 160, 260]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_20) (n:=6) (by decide +kernel) block4111_20_0_6) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_20Unit : (win reps4 20 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 20 1 = [[17, 66, 160, 260]] by decide +kernel]
  exact head4111_20
theorem block4111_21_0_5 : part kit data 1 1 1 [20, 33, 66, 136] (win p41_21 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_21 : [[20, 33, 66, 136]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_21) (n:=5) (by decide +kernel) block4111_21_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_21Unit : (win reps4 21 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 21 1 = [[20, 33, 66, 136]] by decide +kernel]
  exact head4111_21
theorem block4111_22_0_4 : part kit data 1 1 1 [20, 33, 66, 264] (win p41_22 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_22 : [[20, 33, 66, 264]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_22) (n:=4) (by decide +kernel) block4111_22_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_22Unit : (win reps4 22 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 22 1 = [[20, 33, 66, 264]] by decide +kernel]
  exact head4111_22
theorem block4111_23_0_4 : part kit data 1 1 1 [20, 33, 192, 258] (win p41_23 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_23 : [[20, 33, 192, 258]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_23) (n:=4) (by decide +kernel) block4111_23_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_23Unit : (win reps4 23 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 23 1 = [[20, 33, 192, 258]] by decide +kernel]
  exact head4111_23

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4111_24_0_4 : part kit data 1 1 1 [20, 65, 136, 258] (win p41_24 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_24 : [[20, 65, 136, 258]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_24) (n:=4) (by decide +kernel) block4111_24_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_24Unit : (win reps4 24 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 24 1 = [[20, 65, 136, 258]] by decide +kernel]
  exact head4111_24
theorem block4111_25_0_5 : part kit data 1 1 1 [20, 65, 160, 258] (win p41_25 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_25 : [[20, 65, 160, 258]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_25) (n:=5) (by decide +kernel) block4111_25_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_25Unit : (win reps4 25 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 25 1 = [[20, 65, 160, 258]] by decide +kernel]
  exact head4111_25
theorem block4111_26_0_4 : part kit data 1 1 1 [20, 65, 160, 264] (win p41_26 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_26 : [[20, 65, 160, 264]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_26) (n:=4) (by decide +kernel) block4111_26_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_26Unit : (win reps4 26 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 26 1 = [[20, 65, 160, 264]] by decide +kernel]
  exact head4111_26
theorem block4111_27_0_5 : part kit data 1 1 1 [48, 65, 132, 258] (win p41_27 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_27 : [[48, 65, 132, 258]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_27) (n:=5) (by decide +kernel) block4111_27_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_27Unit : (win reps4 27 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 27 1 = [[48, 65, 132, 258]] by decide +kernel]
  exact head4111_27

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book4111Join_1_3 : (win reps4 1 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head4111_1Unit head4111_2Unit
theorem book4111Join_0_3 : (win reps4 0 3).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head4111_0Unit book4111Join_1_3
theorem book4111Join_3_5 : (win reps4 3 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=3) (n:=1) (m:=1) head4111_3Unit head4111_4Unit
theorem book4111Join_5_7 : (win reps4 5 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=5) (n:=1) (m:=1) head4111_5Unit head4111_6Unit
theorem book4111Join_3_7 : (win reps4 3 4).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=3) (n:=2) (m:=2) book4111Join_3_5 book4111Join_5_7
theorem book4111Join_0_7 : (win reps4 0 7).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=0) (n:=3) (m:=4) book4111Join_0_3 book4111Join_3_7
theorem book4111Join_8_10 : (win reps4 8 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=8) (n:=1) (m:=1) head4111_8Unit head4111_9Unit
theorem book4111Join_7_10 : (win reps4 7 3).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=7) (n:=1) (m:=2) head4111_7Unit book4111Join_8_10
theorem book4111Join_10_12 : (win reps4 10 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=10) (n:=1) (m:=1) head4111_10Unit head4111_11Unit
theorem book4111Join_12_14 : (win reps4 12 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=12) (n:=1) (m:=1) head4111_12Unit head4111_13Unit
theorem book4111Join_10_14 : (win reps4 10 4).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=10) (n:=2) (m:=2) book4111Join_10_12 book4111Join_12_14
theorem book4111Join_7_14 : (win reps4 7 7).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=7) (n:=3) (m:=4) book4111Join_7_10 book4111Join_10_14
theorem book4111Join_0_14 : (win reps4 0 14).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=0) (n:=7) (m:=7) book4111Join_0_7 book4111Join_7_14
theorem book4111Join_15_17 : (win reps4 15 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=15) (n:=1) (m:=1) head4111_15Unit head4111_16Unit
theorem book4111Join_14_17 : (win reps4 14 3).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=14) (n:=1) (m:=2) head4111_14Unit book4111Join_15_17
theorem book4111Join_17_19 : (win reps4 17 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=17) (n:=1) (m:=1) head4111_17Unit head4111_18Unit
theorem book4111Join_19_21 : (win reps4 19 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=19) (n:=1) (m:=1) head4111_19Unit head4111_20Unit
theorem book4111Join_17_21 : (win reps4 17 4).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=17) (n:=2) (m:=2) book4111Join_17_19 book4111Join_19_21
theorem book4111Join_14_21 : (win reps4 14 7).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=14) (n:=3) (m:=4) book4111Join_14_17 book4111Join_17_21
theorem book4111Join_22_24 : (win reps4 22 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=22) (n:=1) (m:=1) head4111_22Unit head4111_23Unit
theorem book4111Join_21_24 : (win reps4 21 3).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=21) (n:=1) (m:=2) head4111_21Unit book4111Join_22_24
theorem book4111Join_24_26 : (win reps4 24 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=24) (n:=1) (m:=1) head4111_24Unit head4111_25Unit
theorem book4111Join_26_28 : (win reps4 26 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=26) (n:=1) (m:=1) head4111_26Unit head4111_27Unit
theorem book4111Join_24_28 : (win reps4 24 4).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=24) (n:=2) (m:=2) book4111Join_24_26 book4111Join_26_28
theorem book4111Join_21_28 : (win reps4 21 7).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=21) (n:=3) (m:=4) book4111Join_21_24 book4111Join_24_28
theorem book4111Join_14_28 : (win reps4 14 14).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=14) (n:=7) (m:=7) book4111Join_14_21 book4111Join_21_28
theorem book4111Join_0_28 : (win reps4 0 28).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=0) (n:=14) (m:=14) book4111Join_0_14 book4111Join_14_28
theorem book4111 : (kit.heads 4).all (rowCheck kit data bundle 4 1 1 1) = true :=
  endAll (xs:=reps4) (n:=28) (by decide +kernel) book4111Join_0_28

end EFL13M33Three.QuadNine.OddFour.Tables.Y3
set_option Elab.async false

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_0_0_20 : part kit data 3 1 0 [5, 10, 48] (win p33_0 0 20) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_0 : [[5, 10, 48]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_0) (n:=20) (by decide +kernel) block3310_0_0_20) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_0Unit : (win reps3 0 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 0 1 = [[5, 10, 48]] by decide +kernel]
  exact head3310_0
theorem block3310_1_0_23 : part kit data 3 1 0 [5, 10, 80] (win p33_1 0 23) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_1 : [[5, 10, 80]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_1) (n:=23) (by decide +kernel) block3310_1_0_23) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_1Unit : (win reps3 1 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 1 1 = [[5, 10, 80]] by decide +kernel]
  exact head3310_1
theorem block3310_2_0_24 : part kit data 3 1 0 [5, 10, 192] (win p33_2 0 24) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_2 : [[5, 10, 192]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_2) (n:=24) (by decide +kernel) block3310_2_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_2Unit : (win reps3 2 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 2 1 = [[5, 10, 192]] by decide +kernel]
  exact head3310_2
theorem block3310_3_0_22 : part kit data 3 1 0 [5, 18, 40] (win p33_3 0 22) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_3 : [[5, 18, 40]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_3) (n:=22) (by decide +kernel) block3310_3_0_22) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_3Unit : (win reps3 3 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 3 1 = [[5, 18, 40]] by decide +kernel]
  exact head3310_3
theorem block3310_4_0_22 : part kit data 3 1 0 [5, 18, 136] (win p33_4 0 22) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_4 : [[5, 18, 136]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_4) (n:=22) (by decide +kernel) block3310_4_0_22) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_4Unit : (win reps3 4 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 4 1 = [[5, 18, 136]] by decide +kernel]
  exact head3310_4
theorem block3310_5_0_23 : part kit data 3 1 0 [5, 18, 160] (win p33_5 0 23) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_5 : [[5, 18, 160]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_5) (n:=23) (by decide +kernel) block3310_5_0_23) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_5Unit : (win reps3 5 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 5 1 = [[5, 18, 160]] by decide +kernel]
  exact head3310_5
theorem block3310_6_0_26 : part kit data 3 1 0 [5, 18, 192] (win p33_6 0 26) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_6 : [[5, 18, 192]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_6) (n:=26) (by decide +kernel) block3310_6_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_6Unit : (win reps3 6 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 6 1 = [[5, 18, 192]] by decide +kernel]
  exact head3310_6
theorem block3310_7_0_25 : part kit data 3 1 0 [5, 18, 264] (win p33_7 0 25) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_7 : [[5, 18, 264]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_7) (n:=25) (by decide +kernel) block3310_7_0_25) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_7Unit : (win reps3 7 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 7 1 = [[5, 18, 264]] by decide +kernel]
  exact head3310_7

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_8_0_22 : part kit data 3 1 0 [5, 24, 34] (win p33_8 0 22) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_8 : [[5, 24, 34]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_8) (n:=22) (by decide +kernel) block3310_8_0_22) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_8Unit : (win reps3 8 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 8 1 = [[5, 24, 34]] by decide +kernel]
  exact head3310_8
theorem block3310_9_0_24 : part kit data 3 1 0 [5, 24, 66] (win p33_9 0 24) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_9 : [[5, 24, 66]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_9) (n:=24) (by decide +kernel) block3310_9_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_9Unit : (win reps3 9 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 9 1 = [[5, 24, 66]] by decide +kernel]
  exact head3310_9
theorem block3310_10_0_24 : part kit data 3 1 0 [5, 24, 160] (win p33_10 0 24) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_10 : [[5, 24, 160]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_10) (n:=24) (by decide +kernel) block3310_10_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_10Unit : (win reps3 10 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 10 1 = [[5, 24, 160]] by decide +kernel]
  exact head3310_10
theorem block3310_11_0_31 : part kit data 3 1 0 [5, 24, 192] (win p33_11 0 31) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_11 : [[5, 24, 192]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_11) (n:=31) (by decide +kernel) block3310_11_0_31) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_11Unit : (win reps3 11 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 11 1 = [[5, 24, 192]] by decide +kernel]
  exact head3310_11
theorem block3310_12_0_24 : part kit data 3 1 0 [5, 24, 258] (win p33_12 0 24) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_12 : [[5, 24, 258]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_12) (n:=24) (by decide +kernel) block3310_12_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_12Unit : (win reps3 12 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 12 1 = [[5, 24, 258]] by decide +kernel]
  exact head3310_12
theorem block3310_13_0_27 : part kit data 3 1 0 [5, 48, 66] (win p33_13 0 27) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_13 : [[5, 48, 66]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_13) (n:=27) (by decide +kernel) block3310_13_0_27) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_13Unit : (win reps3 13 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 13 1 = [[5, 48, 66]] by decide +kernel]
  exact head3310_13
theorem block3310_14_0_23 : part kit data 3 1 0 [5, 48, 192] (win p33_14 0 23) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_14 : [[5, 48, 192]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_14) (n:=23) (by decide +kernel) block3310_14_0_23) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_14Unit : (win reps3 14 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 14 1 = [[5, 48, 192]] by decide +kernel]
  exact head3310_14
theorem block3310_15_0_22 : part kit data 3 1 0 [5, 48, 258] (win p33_15 0 22) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_15 : [[5, 48, 258]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_15) (n:=22) (by decide +kernel) block3310_15_0_22) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_15Unit : (win reps3 15 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 15 1 = [[5, 48, 258]] by decide +kernel]
  exact head3310_15

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_16_0_24 : part kit data 3 1 0 [5, 66, 136] (win p33_16 0 24) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_16 : [[5, 66, 136]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_16) (n:=24) (by decide +kernel) block3310_16_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_16Unit : (win reps3 16 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 16 1 = [[5, 66, 136]] by decide +kernel]
  exact head3310_16
theorem block3310_17_0_27 : part kit data 3 1 0 [5, 66, 160] (win p33_17 0 27) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_17 : [[5, 66, 160]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_17) (n:=27) (by decide +kernel) block3310_17_0_27) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_17Unit : (win reps3 17 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 17 1 = [[5, 66, 160]] by decide +kernel]
  exact head3310_17
theorem block3310_18_0_25 : part kit data 3 1 0 [5, 66, 264] (win p33_18 0 25) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_18 : [[5, 66, 264]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_18) (n:=25) (by decide +kernel) block3310_18_0_25) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_18Unit : (win reps3 18 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 18 1 = [[5, 66, 264]] by decide +kernel]
  exact head3310_18
theorem block3310_19_0_23 : part kit data 3 1 0 [5, 80, 160] (win p33_19 0 23) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_19 : [[5, 80, 160]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_19) (n:=23) (by decide +kernel) block3310_19_0_23) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_19Unit : (win reps3 19 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 19 1 = [[5, 80, 160]] by decide +kernel]
  exact head3310_19
theorem block3310_20_0_25 : part kit data 3 1 0 [5, 80, 258] (win p33_20 0 25) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_20 : [[5, 80, 258]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_20) (n:=25) (by decide +kernel) block3310_20_0_25) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_20Unit : (win reps3 20 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 20 1 = [[5, 80, 258]] by decide +kernel]
  exact head3310_20
theorem block3310_21_0_25 : part kit data 3 1 0 [5, 80, 264] (win p33_21 0 25) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_21 : [[5, 80, 264]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_21) (n:=25) (by decide +kernel) block3310_21_0_25) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_21Unit : (win reps3 21 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 21 1 = [[5, 80, 264]] by decide +kernel]
  exact head3310_21
theorem block3310_22_0_35 : part kit data 3 1 0 [5, 192, 258] (win p33_22 0 35) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_22 : [[5, 192, 258]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_22) (n:=35) (by decide +kernel) block3310_22_0_35) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_22Unit : (win reps3 22 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 22 1 = [[5, 192, 258]] by decide +kernel]
  exact head3310_22
theorem block3310_23_0_25 : part kit data 3 1 0 [17, 34, 132] (win p33_23 0 25) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_23 : [[17, 34, 132]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_23) (n:=25) (by decide +kernel) block3310_23_0_25) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_23Unit : (win reps3 23 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 23 1 = [[17, 34, 132]] by decide +kernel]
  exact head3310_23

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_24_0_28 : part kit data 3 1 0 [17, 34, 192] (win p33_24 0 28) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_24 : [[17, 34, 192]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_24) (n:=28) (by decide +kernel) block3310_24_0_28) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_24Unit : (win reps3 24 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 24 1 = [[17, 34, 192]] by decide +kernel]
  exact head3310_24
theorem block3310_25_0_25 : part kit data 3 1 0 [17, 34, 260] (win p33_25 0 25) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_25 : [[17, 34, 260]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_25) (n:=25) (by decide +kernel) block3310_25_0_25) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_25Unit : (win reps3 25 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 25 1 = [[17, 34, 260]] by decide +kernel]
  exact head3310_25
theorem block3310_26_0_22 : part kit data 3 1 0 [17, 36, 66] (win p33_26 0 22) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_26 : [[17, 36, 66]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_26) (n:=22) (by decide +kernel) block3310_26_0_22) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_26Unit : (win reps3 26 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 26 1 = [[17, 36, 66]] by decide +kernel]
  exact head3310_26
theorem block3310_27_0_27 : part kit data 3 1 0 [17, 36, 192] (win p33_27 0 27) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_27 : [[17, 36, 192]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_27) (n:=27) (by decide +kernel) block3310_27_0_27) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_27Unit : (win reps3 27 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 27 1 = [[17, 36, 192]] by decide +kernel]
  exact head3310_27
theorem block3310_28_0_24 : part kit data 3 1 0 [17, 36, 258] (win p33_28 0 24) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_28 : [[17, 36, 258]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_28) (n:=24) (by decide +kernel) block3310_28_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_28Unit : (win reps3 28 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 28 1 = [[17, 36, 258]] by decide +kernel]
  exact head3310_28
theorem block3310_29_0_24 : part kit data 3 1 0 [17, 66, 132] (win p33_29 0 24) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_29 : [[17, 66, 132]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_29) (n:=24) (by decide +kernel) block3310_29_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_29Unit : (win reps3 29 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 29 1 = [[17, 66, 132]] by decide +kernel]
  exact head3310_29
theorem block3310_30_0_24 : part kit data 3 1 0 [17, 66, 160] (win p33_30 0 24) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_30 : [[17, 66, 160]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_30) (n:=24) (by decide +kernel) block3310_30_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_30Unit : (win reps3 30 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 30 1 = [[17, 66, 160]] by decide +kernel]
  exact head3310_30
theorem block3310_31_0_28 : part kit data 3 1 0 [17, 66, 260] (win p33_31 0 28) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_31 : [[17, 66, 260]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_31) (n:=28) (by decide +kernel) block3310_31_0_28) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_31Unit : (win reps3 31 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 31 1 = [[17, 66, 260]] by decide +kernel]
  exact head3310_31

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_32_0_24 : part kit data 3 1 0 [17, 132, 258] (win p33_32 0 24) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_32 : [[17, 132, 258]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_32) (n:=24) (by decide +kernel) block3310_32_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_32Unit : (win reps3 32 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 32 1 = [[17, 132, 258]] by decide +kernel]
  exact head3310_32
theorem block3310_33_0_29 : part kit data 3 1 0 [17, 132, 264] (win p33_33 0 29) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_33 : [[17, 132, 264]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_33) (n:=29) (by decide +kernel) block3310_33_0_29) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_33Unit : (win reps3 33 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 33 1 = [[17, 132, 264]] by decide +kernel]
  exact head3310_33
theorem block3310_34_0_23 : part kit data 3 1 0 [17, 160, 258] (win p33_34 0 23) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_34 : [[17, 160, 258]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_34) (n:=23) (by decide +kernel) block3310_34_0_23) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_34Unit : (win reps3 34 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 34 1 = [[17, 160, 258]] by decide +kernel]
  exact head3310_34
theorem block3310_35_0_26 : part kit data 3 1 0 [17, 160, 260] (win p33_35 0 26) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_35 : [[17, 160, 260]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_35) (n:=26) (by decide +kernel) block3310_35_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_35Unit : (win reps3 35 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 35 1 = [[17, 160, 260]] by decide +kernel]
  exact head3310_35
theorem block3310_36_0_26 : part kit data 3 1 0 [17, 192, 258] (win p33_36 0 26) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_36 : [[17, 192, 258]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_36) (n:=26) (by decide +kernel) block3310_36_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_36Unit : (win reps3 36 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 36 1 = [[17, 192, 258]] by decide +kernel]
  exact head3310_36
theorem block3310_37_0_30 : part kit data 3 1 0 [17, 192, 260] (win p33_37 0 30) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_37 : [[17, 192, 260]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_37) (n:=30) (by decide +kernel) block3310_37_0_30) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_37Unit : (win reps3 37 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 37 1 = [[17, 192, 260]] by decide +kernel]
  exact head3310_37
theorem block3310_38_0_23 : part kit data 3 1 0 [20, 33, 66] (win p33_38 0 23) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_38 : [[20, 33, 66]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_38) (n:=23) (by decide +kernel) block3310_38_0_23) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_38Unit : (win reps3 38 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 38 1 = [[20, 33, 66]] by decide +kernel]
  exact head3310_38
theorem block3310_39_0_27 : part kit data 3 1 0 [20, 33, 192] (win p33_39 0 27) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_39 : [[20, 33, 192]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_39) (n:=27) (by decide +kernel) block3310_39_0_27) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_39Unit : (win reps3 39 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 39 1 = [[20, 33, 192]] by decide +kernel]
  exact head3310_39

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_40_0_24 : part kit data 3 1 0 [20, 33, 258] (win p33_40 0 24) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_40 : [[20, 33, 258]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_40) (n:=24) (by decide +kernel) block3310_40_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_40Unit : (win reps3 40 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 40 1 = [[20, 33, 258]] by decide +kernel]
  exact head3310_40
theorem block3310_41_0_28 : part kit data 3 1 0 [20, 65, 136] (win p33_41 0 28) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_41 : [[20, 65, 136]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_41) (n:=28) (by decide +kernel) block3310_41_0_28) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_41Unit : (win reps3 41 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 41 1 = [[20, 65, 136]] by decide +kernel]
  exact head3310_41
theorem block3310_42_0_26 : part kit data 3 1 0 [20, 65, 160] (win p33_42 0 26) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_42 : [[20, 65, 160]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_42) (n:=26) (by decide +kernel) block3310_42_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_42Unit : (win reps3 42 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 42 1 = [[20, 65, 160]] by decide +kernel]
  exact head3310_42
theorem block3310_43_0_28 : part kit data 3 1 0 [20, 65, 258] (win p33_43 0 28) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_43 : [[20, 65, 258]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_43) (n:=28) (by decide +kernel) block3310_43_0_28) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_43Unit : (win reps3 43 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 43 1 = [[20, 65, 258]] by decide +kernel]
  exact head3310_43
theorem block3310_44_0_25 : part kit data 3 1 0 [20, 65, 264] (win p33_44 0 25) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_44 : [[20, 65, 264]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_44) (n:=25) (by decide +kernel) block3310_44_0_25) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_44Unit : (win reps3 44 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 44 1 = [[20, 65, 264]] by decide +kernel]
  exact head3310_44
theorem block3310_45_0_24 : part kit data 3 1 0 [20, 136, 257] (win p33_45 0 24) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_45 : [[20, 136, 257]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_45) (n:=24) (by decide +kernel) block3310_45_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_45Unit : (win reps3 45 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 45 1 = [[20, 136, 257]] by decide +kernel]
  exact head3310_45
theorem block3310_46_0_26 : part kit data 3 1 0 [20, 160, 257] (win p33_46 0 26) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_46 : [[20, 160, 257]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_46) (n:=26) (by decide +kernel) block3310_46_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_46Unit : (win reps3 46 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 46 1 = [[20, 160, 257]] by decide +kernel]
  exact head3310_46
theorem block3310_47_0_23 : part kit data 3 1 0 [20, 160, 264] (win p33_47 0 23) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_47 : [[20, 160, 264]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_47) (n:=23) (by decide +kernel) block3310_47_0_23) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_47Unit : (win reps3 47 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 47 1 = [[20, 160, 264]] by decide +kernel]
  exact head3310_47

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_48_0_30 : part kit data 3 1 0 [20, 192, 257] (win p33_48 0 30) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_48 : [[20, 192, 257]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_48) (n:=30) (by decide +kernel) block3310_48_0_30) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_48Unit : (win reps3 48 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 48 1 = [[20, 192, 257]] by decide +kernel]
  exact head3310_48
theorem block3310_49_0_31 : part kit data 3 1 0 [20, 192, 264] (win p33_49 0 31) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_49 : [[20, 192, 264]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_49) (n:=31) (by decide +kernel) block3310_49_0_31) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_49Unit : (win reps3 49 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 49 1 = [[20, 192, 264]] by decide +kernel]
  exact head3310_49
theorem block3310_50_0_26 : part kit data 3 1 0 [48, 65, 132] (win p33_50 0 26) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_50 : [[48, 65, 132]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_50) (n:=26) (by decide +kernel) block3310_50_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_50Unit : (win reps3 50 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 50 1 = [[48, 65, 132]] by decide +kernel]
  exact head3310_50
theorem block3310_51_0_24 : part kit data 3 1 0 [48, 65, 258] (win p33_51 0 24) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_51 : [[48, 65, 258]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_51) (n:=24) (by decide +kernel) block3310_51_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_51Unit : (win reps3 51 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 51 1 = [[48, 65, 258]] by decide +kernel]
  exact head3310_51
theorem block3310_52_0_26 : part kit data 3 1 0 [48, 65, 260] (win p33_52 0 26) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_52 : [[48, 65, 260]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_52) (n:=26) (by decide +kernel) block3310_52_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_52Unit : (win reps3 52 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 52 1 = [[48, 65, 260]] by decide +kernel]
  exact head3310_52
theorem block3310_53_0_29 : part kit data 3 1 0 [48, 192, 257] (win p33_53 0 29) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_53 : [[48, 192, 257]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_53) (n:=29) (by decide +kernel) block3310_53_0_29) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_53Unit : (win reps3 53 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 53 1 = [[48, 192, 257]] by decide +kernel]
  exact head3310_53
theorem block3310_54_0_26 : part kit data 3 1 0 [65, 132, 258] (win p33_54 0 26) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_54 : [[65, 132, 258]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_54) (n:=26) (by decide +kernel) block3310_54_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_54Unit : (win reps3 54 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 54 1 = [[65, 132, 258]] by decide +kernel]
  exact head3310_54
theorem block3310_55_0_31 : part kit data 3 1 0 [65, 160, 258] (win p33_55 0 31) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_55 : [[65, 160, 258]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_55) (n:=31) (by decide +kernel) block3310_55_0_31) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_55Unit : (win reps3 55 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 55 1 = [[65, 160, 258]] by decide +kernel]
  exact head3310_55

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_56_0_27 : part kit data 3 1 0 [65, 160, 260] (win p33_56 0 27) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_56 : [[65, 160, 260]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_56) (n:=27) (by decide +kernel) block3310_56_0_27) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_56Unit : (win reps3 56 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 56 1 = [[65, 160, 260]] by decide +kernel]
  exact head3310_56
theorem block3310_57_0_25 : part kit data 3 1 0 [80, 160, 257] (win p33_57 0 25) 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_57 : [[80, 160, 257]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_57) (n:=25) (by decide +kernel) block3310_57_0_25) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_57Unit : (win reps3 57 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 57 1 = [[80, 160, 257]] by decide +kernel]
  exact head3310_57

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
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
theorem book3310Join_21_23 : (win reps3 21 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=21) (n:=1) (m:=1) head3310_21Unit head3310_22Unit
theorem book3310Join_23_25 : (win reps3 23 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=23) (n:=1) (m:=1) head3310_23Unit head3310_24Unit
theorem book3310Join_21_25 : (win reps3 21 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=21) (n:=2) (m:=2) book3310Join_21_23 book3310Join_23_25
theorem book3310Join_25_27 : (win reps3 25 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=25) (n:=1) (m:=1) head3310_25Unit head3310_26Unit
theorem book3310Join_27_29 : (win reps3 27 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=27) (n:=1) (m:=1) head3310_27Unit head3310_28Unit
theorem book3310Join_25_29 : (win reps3 25 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=25) (n:=2) (m:=2) book3310Join_25_27 book3310Join_27_29
theorem book3310Join_21_29 : (win reps3 21 8).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=21) (n:=4) (m:=4) book3310Join_21_25 book3310Join_25_29
theorem book3310Join_14_29 : (win reps3 14 15).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=14) (n:=7) (m:=8) book3310Join_14_21 book3310Join_21_29
theorem book3310Join_0_29 : (win reps3 0 29).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=0) (n:=14) (m:=15) book3310Join_0_14 book3310Join_14_29
theorem book3310Join_30_32 : (win reps3 30 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=30) (n:=1) (m:=1) head3310_30Unit head3310_31Unit
theorem book3310Join_29_32 : (win reps3 29 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=29) (n:=1) (m:=2) head3310_29Unit book3310Join_30_32
theorem book3310Join_32_34 : (win reps3 32 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=32) (n:=1) (m:=1) head3310_32Unit head3310_33Unit
theorem book3310Join_34_36 : (win reps3 34 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=34) (n:=1) (m:=1) head3310_34Unit head3310_35Unit
theorem book3310Join_32_36 : (win reps3 32 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=32) (n:=2) (m:=2) book3310Join_32_34 book3310Join_34_36
theorem book3310Join_29_36 : (win reps3 29 7).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=29) (n:=3) (m:=4) book3310Join_29_32 book3310Join_32_36
theorem book3310Join_37_39 : (win reps3 37 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=37) (n:=1) (m:=1) head3310_37Unit head3310_38Unit
theorem book3310Join_36_39 : (win reps3 36 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=36) (n:=1) (m:=2) head3310_36Unit book3310Join_37_39
theorem book3310Join_39_41 : (win reps3 39 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=39) (n:=1) (m:=1) head3310_39Unit head3310_40Unit
theorem book3310Join_41_43 : (win reps3 41 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=41) (n:=1) (m:=1) head3310_41Unit head3310_42Unit
theorem book3310Join_39_43 : (win reps3 39 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=39) (n:=2) (m:=2) book3310Join_39_41 book3310Join_41_43
theorem book3310Join_36_43 : (win reps3 36 7).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=36) (n:=3) (m:=4) book3310Join_36_39 book3310Join_39_43
theorem book3310Join_29_43 : (win reps3 29 14).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=29) (n:=7) (m:=7) book3310Join_29_36 book3310Join_36_43
theorem book3310Join_44_46 : (win reps3 44 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=44) (n:=1) (m:=1) head3310_44Unit head3310_45Unit
theorem book3310Join_43_46 : (win reps3 43 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=43) (n:=1) (m:=2) head3310_43Unit book3310Join_44_46
theorem book3310Join_46_48 : (win reps3 46 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=46) (n:=1) (m:=1) head3310_46Unit head3310_47Unit
theorem book3310Join_48_50 : (win reps3 48 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=48) (n:=1) (m:=1) head3310_48Unit head3310_49Unit
theorem book3310Join_46_50 : (win reps3 46 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=46) (n:=2) (m:=2) book3310Join_46_48 book3310Join_48_50
theorem book3310Join_43_50 : (win reps3 43 7).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=43) (n:=3) (m:=4) book3310Join_43_46 book3310Join_46_50
theorem book3310Join_50_52 : (win reps3 50 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=50) (n:=1) (m:=1) head3310_50Unit head3310_51Unit
theorem book3310Join_52_54 : (win reps3 52 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=52) (n:=1) (m:=1) head3310_52Unit head3310_53Unit
theorem book3310Join_50_54 : (win reps3 50 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=50) (n:=2) (m:=2) book3310Join_50_52 book3310Join_52_54
theorem book3310Join_54_56 : (win reps3 54 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=54) (n:=1) (m:=1) head3310_54Unit head3310_55Unit
theorem book3310Join_56_58 : (win reps3 56 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=56) (n:=1) (m:=1) head3310_56Unit head3310_57Unit
theorem book3310Join_54_58 : (win reps3 54 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=54) (n:=2) (m:=2) book3310Join_54_56 book3310Join_56_58
theorem book3310Join_50_58 : (win reps3 50 8).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=50) (n:=4) (m:=4) book3310Join_50_54 book3310Join_54_58
theorem book3310Join_43_58 : (win reps3 43 15).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=43) (n:=7) (m:=8) book3310Join_43_50 book3310Join_50_58
theorem book3310Join_29_58 : (win reps3 29 29).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=29) (n:=14) (m:=15) book3310Join_29_43 book3310Join_43_58
theorem book3310Join_0_58 : (win reps3 0 58).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=0) (n:=29) (m:=29) book3310Join_0_29 book3310Join_29_58
theorem book3310 : (kit.heads 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  endAll (xs:=reps3) (n:=58) (by decide +kernel) book3310Join_0_58

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_0_0_28 : part kit data 2 2 0 [5, 10, 48] (win p32_0 0 28) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_0 : [[5, 10, 48]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_0) (n:=28) (by decide +kernel) block3220_0_0_28) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_0Unit : (win reps3 0 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 0 1 = [[5, 10, 48]] by decide +kernel]
  exact head3220_0
theorem block3220_1_0_30 : part kit data 2 2 0 [5, 10, 80] (win p32_1 0 30) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_1 : [[5, 10, 80]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_1) (n:=30) (by decide +kernel) block3220_1_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_1Unit : (win reps3 1 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 1 1 = [[5, 10, 80]] by decide +kernel]
  exact head3220_1
theorem block3220_2_0_25 : part kit data 2 2 0 [5, 10, 192] (win p32_2 0 25) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_2 : [[5, 10, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_2) (n:=25) (by decide +kernel) block3220_2_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_2Unit : (win reps3 2 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 2 1 = [[5, 10, 192]] by decide +kernel]
  exact head3220_2
theorem block3220_3_0_33 : part kit data 2 2 0 [5, 18, 40] (win p32_3 0 33) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_3 : [[5, 18, 40]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_3) (n:=33) (by decide +kernel) block3220_3_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_3Unit : (win reps3 3 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 3 1 = [[5, 18, 40]] by decide +kernel]
  exact head3220_3
theorem block3220_4_0_35 : part kit data 2 2 0 [5, 18, 136] (win p32_4 0 35) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_4 : [[5, 18, 136]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_4) (n:=35) (by decide +kernel) block3220_4_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_4Unit : (win reps3 4 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 4 1 = [[5, 18, 136]] by decide +kernel]
  exact head3220_4
theorem block3220_5_0_31 : part kit data 2 2 0 [5, 18, 160] (win p32_5 0 31) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_5 : [[5, 18, 160]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_5) (n:=31) (by decide +kernel) block3220_5_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_5Unit : (win reps3 5 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 5 1 = [[5, 18, 160]] by decide +kernel]
  exact head3220_5
theorem block3220_6_0_33 : part kit data 2 2 0 [5, 18, 192] (win p32_6 0 33) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_6 : [[5, 18, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_6) (n:=33) (by decide +kernel) block3220_6_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_6Unit : (win reps3 6 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 6 1 = [[5, 18, 192]] by decide +kernel]
  exact head3220_6
theorem block3220_7_0_30 : part kit data 2 2 0 [5, 18, 264] (win p32_7 0 30) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_7 : [[5, 18, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_7) (n:=30) (by decide +kernel) block3220_7_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_7Unit : (win reps3 7 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 7 1 = [[5, 18, 264]] by decide +kernel]
  exact head3220_7

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_8_0_25 : part kit data 2 2 0 [5, 24, 34] (win p32_8 0 25) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_8 : [[5, 24, 34]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_8) (n:=25) (by decide +kernel) block3220_8_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_8Unit : (win reps3 8 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 8 1 = [[5, 24, 34]] by decide +kernel]
  exact head3220_8
theorem block3220_9_0_27 : part kit data 2 2 0 [5, 24, 66] (win p32_9 0 27) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_9 : [[5, 24, 66]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_9) (n:=27) (by decide +kernel) block3220_9_0_27) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_9Unit : (win reps3 9 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 9 1 = [[5, 24, 66]] by decide +kernel]
  exact head3220_9
theorem block3220_10_0_30 : part kit data 2 2 0 [5, 24, 160] (win p32_10 0 30) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_10 : [[5, 24, 160]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_10) (n:=30) (by decide +kernel) block3220_10_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_10Unit : (win reps3 10 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 10 1 = [[5, 24, 160]] by decide +kernel]
  exact head3220_10
theorem block3220_11_0_32 : part kit data 2 2 0 [5, 24, 192] (win p32_11 0 32) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_11 : [[5, 24, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_11) (n:=32) (by decide +kernel) block3220_11_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_11Unit : (win reps3 11 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 11 1 = [[5, 24, 192]] by decide +kernel]
  exact head3220_11
theorem block3220_12_0_31 : part kit data 2 2 0 [5, 24, 258] (win p32_12 0 31) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_12 : [[5, 24, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_12) (n:=31) (by decide +kernel) block3220_12_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_12Unit : (win reps3 12 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 12 1 = [[5, 24, 258]] by decide +kernel]
  exact head3220_12
theorem block3220_13_0_33 : part kit data 2 2 0 [5, 48, 66] (win p32_13 0 33) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_13 : [[5, 48, 66]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_13) (n:=33) (by decide +kernel) block3220_13_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_13Unit : (win reps3 13 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 13 1 = [[5, 48, 66]] by decide +kernel]
  exact head3220_13
theorem block3220_14_0_30 : part kit data 2 2 0 [5, 48, 192] (win p32_14 0 30) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_14 : [[5, 48, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_14) (n:=30) (by decide +kernel) block3220_14_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_14Unit : (win reps3 14 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 14 1 = [[5, 48, 192]] by decide +kernel]
  exact head3220_14
theorem block3220_15_0_30 : part kit data 2 2 0 [5, 48, 258] (win p32_15 0 30) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_15 : [[5, 48, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_15) (n:=30) (by decide +kernel) block3220_15_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_15Unit : (win reps3 15 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 15 1 = [[5, 48, 258]] by decide +kernel]
  exact head3220_15

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_16_0_33 : part kit data 2 2 0 [5, 66, 136] (win p32_16 0 33) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_16 : [[5, 66, 136]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_16) (n:=33) (by decide +kernel) block3220_16_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_16Unit : (win reps3 16 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 16 1 = [[5, 66, 136]] by decide +kernel]
  exact head3220_16
theorem block3220_17_0_30 : part kit data 2 2 0 [5, 66, 160] (win p32_17 0 30) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_17 : [[5, 66, 160]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_17) (n:=30) (by decide +kernel) block3220_17_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_17Unit : (win reps3 17 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 17 1 = [[5, 66, 160]] by decide +kernel]
  exact head3220_17
theorem block3220_18_0_30 : part kit data 2 2 0 [5, 66, 264] (win p32_18 0 30) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_18 : [[5, 66, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_18) (n:=30) (by decide +kernel) block3220_18_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_18Unit : (win reps3 18 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 18 1 = [[5, 66, 264]] by decide +kernel]
  exact head3220_18
theorem block3220_19_0_28 : part kit data 2 2 0 [5, 80, 160] (win p32_19 0 28) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_19 : [[5, 80, 160]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_19) (n:=28) (by decide +kernel) block3220_19_0_28) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_19Unit : (win reps3 19 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 19 1 = [[5, 80, 160]] by decide +kernel]
  exact head3220_19
theorem block3220_20_0_37 : part kit data 2 2 0 [5, 80, 258] (win p32_20 0 37) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_20 : [[5, 80, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_20) (n:=37) (by decide +kernel) block3220_20_0_37) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_20Unit : (win reps3 20 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 20 1 = [[5, 80, 258]] by decide +kernel]
  exact head3220_20
theorem block3220_21_0_34 : part kit data 2 2 0 [5, 80, 264] (win p32_21 0 34) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_21 : [[5, 80, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_21) (n:=34) (by decide +kernel) block3220_21_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_21Unit : (win reps3 21 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 21 1 = [[5, 80, 264]] by decide +kernel]
  exact head3220_21
theorem block3220_22_0_36 : part kit data 2 2 0 [5, 192, 258] (win p32_22 0 36) 373412954714199342600818536012373916350575322071039 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_22_36_39 : part kit data 2 2 0 [5, 192, 258] (win p32_22 36 3) 47499516837124644715588124863407396490283034152338 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_22Join_0_39 : part kit data 2 2 0 [5, 192, 258] (win p32_22 0 39) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=36) (m:=3) block3220_22_0_36 block3220_22_36_39 (by decide +kernel)
theorem head3220_22 : [[5, 192, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_22) (n:=39) (by decide +kernel) block3220_22Join_0_39) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_22Unit : (win reps3 22 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 22 1 = [[5, 192, 258]] by decide +kernel]
  exact head3220_22
theorem block3220_23_0_29 : part kit data 2 2 0 [17, 34, 132] (win p32_23 0 29) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_23 : [[17, 34, 132]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_23) (n:=29) (by decide +kernel) block3220_23_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_23Unit : (win reps3 23 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 23 1 = [[17, 34, 132]] by decide +kernel]
  exact head3220_23

end EFL13M33Three.QuadNine.OddFour.Tables.Y3
set_option Elab.async false

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_24_0_35 : part kit data 2 2 0 [17, 34, 192] (win p32_24 0 35) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_24 : [[17, 34, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_24) (n:=35) (by decide +kernel) block3220_24_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_24Unit : (win reps3 24 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 24 1 = [[17, 34, 192]] by decide +kernel]
  exact head3220_24
theorem block3220_25_0_30 : part kit data 2 2 0 [17, 34, 260] (win p32_25 0 30) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_25 : [[17, 34, 260]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_25) (n:=30) (by decide +kernel) block3220_25_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_25Unit : (win reps3 25 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 25 1 = [[17, 34, 260]] by decide +kernel]
  exact head3220_25
theorem block3220_26_0_29 : part kit data 2 2 0 [17, 36, 66] (win p32_26 0 29) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_26 : [[17, 36, 66]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_26) (n:=29) (by decide +kernel) block3220_26_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_26Unit : (win reps3 26 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 26 1 = [[17, 36, 66]] by decide +kernel]
  exact head3220_26
theorem block3220_27_0_26 : part kit data 2 2 0 [17, 36, 192] (win p32_27 0 26) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_27 : [[17, 36, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_27) (n:=26) (by decide +kernel) block3220_27_0_26) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_27Unit : (win reps3 27 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 27 1 = [[17, 36, 192]] by decide +kernel]
  exact head3220_27
theorem block3220_28_0_28 : part kit data 2 2 0 [17, 36, 258] (win p32_28 0 28) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_28 : [[17, 36, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_28) (n:=28) (by decide +kernel) block3220_28_0_28) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_28Unit : (win reps3 28 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 28 1 = [[17, 36, 258]] by decide +kernel]
  exact head3220_28
theorem block3220_29_0_35 : part kit data 2 2 0 [17, 66, 132] (win p32_29 0 35) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_29 : [[17, 66, 132]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_29) (n:=35) (by decide +kernel) block3220_29_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_29Unit : (win reps3 29 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 29 1 = [[17, 66, 132]] by decide +kernel]
  exact head3220_29
theorem block3220_30_0_36 : part kit data 2 2 0 [17, 66, 160] (win p32_30 0 36) 301069336941716857422759632628030031248616291565567 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_30_36_40 : part kit data 2 2 0 [17, 66, 160] (win p32_30 36 4) 179764803581330591008506018206409539104178224842849 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_30Join_0_40 : part kit data 2 2 0 [17, 66, 160] (win p32_30 0 40) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=36) (m:=4) block3220_30_0_36 block3220_30_36_40 (by decide +kernel)
theorem head3220_30 : [[17, 66, 160]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_30) (n:=40) (by decide +kernel) block3220_30Join_0_40) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_30Unit : (win reps3 30 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 30 1 = [[17, 66, 160]] by decide +kernel]
  exact head3220_30
theorem block3220_31_0_36 : part kit data 2 2 0 [17, 66, 260] (win p32_31 0 36) 350760392959416700368884358491866377650965988769279 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_31_36_37 : part kit data 2 2 0 [17, 66, 260] (win p32_31 36 1) 25576334417403962807100221182536500623633817798217 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_31Join_0_37 : part kit data 2 2 0 [17, 66, 260] (win p32_31 0 37) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=36) (m:=1) block3220_31_0_36 block3220_31_36_37 (by decide +kernel)
theorem head3220_31 : [[17, 66, 260]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_31) (n:=37) (by decide +kernel) block3220_31Join_0_37) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_31Unit : (win reps3 31 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 31 1 = [[17, 66, 260]] by decide +kernel]
  exact head3220_31

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_32_0_30 : part kit data 2 2 0 [17, 132, 258] (win p32_32 0 30) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_32 : [[17, 132, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_32) (n:=30) (by decide +kernel) block3220_32_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_32Unit : (win reps3 32 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 32 1 = [[17, 132, 258]] by decide +kernel]
  exact head3220_32
theorem block3220_33_0_35 : part kit data 2 2 0 [17, 132, 264] (win p32_33 0 35) 349983970214584658193588652284527399363231595888639 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_33_35_38 : part kit data 2 2 0 [17, 132, 264] (win p32_33 35 3) 27174885273468717470457646900235281350273437938176 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_33Join_0_38 : part kit data 2 2 0 [17, 132, 264] (win p32_33 0 38) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=35) (m:=3) block3220_33_0_35 block3220_33_35_38 (by decide +kernel)
theorem head3220_33 : [[17, 132, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_33) (n:=38) (by decide +kernel) block3220_33Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_33Unit : (win reps3 33 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 33 1 = [[17, 132, 264]] by decide +kernel]
  exact head3220_33
theorem block3220_34_0_34 : part kit data 2 2 0 [17, 160, 258] (win p32_34 0 34) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_34 : [[17, 160, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_34) (n:=34) (by decide +kernel) block3220_34_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_34Unit : (win reps3 34 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 34 1 = [[17, 160, 258]] by decide +kernel]
  exact head3220_34
theorem block3220_35_0_34 : part kit data 2 2 0 [17, 160, 260] (win p32_35 0 34) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_35 : [[17, 160, 260]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_35) (n:=34) (by decide +kernel) block3220_35_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_35Unit : (win reps3 35 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 35 1 = [[17, 160, 260]] by decide +kernel]
  exact head3220_35
theorem block3220_36_0_32 : part kit data 2 2 0 [17, 192, 258] (win p32_36 0 32) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_36 : [[17, 192, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_36) (n:=32) (by decide +kernel) block3220_36_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_36Unit : (win reps3 36 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 36 1 = [[17, 192, 258]] by decide +kernel]
  exact head3220_36
theorem block3220_37_0_37 : part kit data 2 2 0 [17, 192, 260] (win p32_37 0 37) 372543047245495060073516692152770671909868922732543 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_37_37_41 : part kit data 2 2 0 [17, 192, 260] (win p32_37 37 4) 118521502897748136291572488890377562320201718976543 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_37Join_0_41 : part kit data 2 2 0 [17, 192, 260] (win p32_37 0 41) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=37) (m:=4) block3220_37_0_37 block3220_37_37_41 (by decide +kernel)
theorem head3220_37 : [[17, 192, 260]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_37) (n:=41) (by decide +kernel) block3220_37Join_0_41) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_37Unit : (win reps3 37 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 37 1 = [[17, 192, 260]] by decide +kernel]
  exact head3220_37
theorem block3220_38_0_33 : part kit data 2 2 0 [20, 33, 66] (win p32_38 0 33) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_38 : [[20, 33, 66]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_38) (n:=33) (by decide +kernel) block3220_38_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_38Unit : (win reps3 38 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 38 1 = [[20, 33, 66]] by decide +kernel]
  exact head3220_38
theorem block3220_39_0_35 : part kit data 2 2 0 [20, 33, 192] (win p32_39 0 35) 374144407478220314333535251112351925973633713831935 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_39_35_36 : part kit data 2 2 0 [20, 33, 192] (win p32_39 35 1) 189998168230044733261063927994431258504608700432384 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_39Join_0_36 : part kit data 2 2 0 [20, 33, 192] (win p32_39 0 36) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=35) (m:=1) block3220_39_0_35 block3220_39_35_36 (by decide +kernel)
theorem head3220_39 : [[20, 33, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_39) (n:=36) (by decide +kernel) block3220_39Join_0_36) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_39Unit : (win reps3 39 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 39 1 = [[20, 33, 192]] by decide +kernel]
  exact head3220_39

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_40_0_27 : part kit data 2 2 0 [20, 33, 258] (win p32_40 0 27) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_40 : [[20, 33, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_40) (n:=27) (by decide +kernel) block3220_40_0_27) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_40Unit : (win reps3 40 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 40 1 = [[20, 33, 258]] by decide +kernel]
  exact head3220_40
theorem block3220_41_0_32 : part kit data 2 2 0 [20, 65, 136] (win p32_41 0 32) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_41 : [[20, 65, 136]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_41) (n:=32) (by decide +kernel) block3220_41_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_41Unit : (win reps3 41 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 41 1 = [[20, 65, 136]] by decide +kernel]
  exact head3220_41
theorem block3220_42_0_29 : part kit data 2 2 0 [20, 65, 160] (win p32_42 0 29) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_42 : [[20, 65, 160]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_42) (n:=29) (by decide +kernel) block3220_42_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_42Unit : (win reps3 42 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 42 1 = [[20, 65, 160]] by decide +kernel]
  exact head3220_42
theorem block3220_43_0_32 : part kit data 2 2 0 [20, 65, 258] (win p32_43 0 32) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_43 : [[20, 65, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_43) (n:=32) (by decide +kernel) block3220_43_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_43Unit : (win reps3 43 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 43 1 = [[20, 65, 258]] by decide +kernel]
  exact head3220_43
theorem block3220_44_0_33 : part kit data 2 2 0 [20, 65, 264] (win p32_44 0 33) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_44 : [[20, 65, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_44) (n:=33) (by decide +kernel) block3220_44_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_44Unit : (win reps3 44 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 44 1 = [[20, 65, 264]] by decide +kernel]
  exact head3220_44
theorem block3220_45_0_33 : part kit data 2 2 0 [20, 136, 257] (win p32_45 0 33) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_45 : [[20, 136, 257]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_45) (n:=33) (by decide +kernel) block3220_45_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_45Unit : (win reps3 45 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 45 1 = [[20, 136, 257]] by decide +kernel]
  exact head3220_45
theorem block3220_46_0_32 : part kit data 2 2 0 [20, 160, 257] (win p32_46 0 32) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_46 : [[20, 160, 257]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_46) (n:=32) (by decide +kernel) block3220_46_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_46Unit : (win reps3 46 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 46 1 = [[20, 160, 257]] by decide +kernel]
  exact head3220_46
theorem block3220_47_0_24 : part kit data 2 2 0 [20, 160, 264] (win p32_47 0 24) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_47 : [[20, 160, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_47) (n:=24) (by decide +kernel) block3220_47_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_47Unit : (win reps3 47 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 47 1 = [[20, 160, 264]] by decide +kernel]
  exact head3220_47

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_48_0_35 : part kit data 2 2 0 [20, 192, 257] (win p32_48 0 35) 268819248071888464887493185237136289687882292002815 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_48_35_40 : part kit data 2 2 0 [20, 192, 257] (win p32_48 35 5) 315827078831569859010217308318830272088155507160073 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_48Join_0_40 : part kit data 2 2 0 [20, 192, 257] (win p32_48 0 40) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=35) (m:=5) block3220_48_0_35 block3220_48_35_40 (by decide +kernel)
theorem head3220_48 : [[20, 192, 257]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_48) (n:=40) (by decide +kernel) block3220_48Join_0_40) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_48Unit : (win reps3 48 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 48 1 = [[20, 192, 257]] by decide +kernel]
  exact head3220_48
theorem block3220_49_0_35 : part kit data 2 2 0 [20, 192, 264] (win p32_49 0 35) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_49 : [[20, 192, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_49) (n:=35) (by decide +kernel) block3220_49_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_49Unit : (win reps3 49 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 49 1 = [[20, 192, 264]] by decide +kernel]
  exact head3220_49
theorem block3220_50_0_34 : part kit data 2 2 0 [48, 65, 132] (win p32_50 0 34) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_50 : [[48, 65, 132]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_50) (n:=34) (by decide +kernel) block3220_50_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_50Unit : (win reps3 50 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 50 1 = [[48, 65, 132]] by decide +kernel]
  exact head3220_50
theorem block3220_51_0_36 : part kit data 2 2 0 [48, 65, 258] (win p32_51 0 36) 366836910970056590930750024733166009689667897655295 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_51_36_38 : part kit data 2 2 0 [48, 65, 258] (win p32_51 36 2) 7353181163730069259232599921319463065094033768452 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_51Join_0_38 : part kit data 2 2 0 [48, 65, 258] (win p32_51 0 38) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=36) (m:=2) block3220_51_0_36 block3220_51_36_38 (by decide +kernel)
theorem head3220_51 : [[48, 65, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_51) (n:=38) (by decide +kernel) block3220_51Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_51Unit : (win reps3 51 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 51 1 = [[48, 65, 258]] by decide +kernel]
  exact head3220_51
theorem block3220_52_0_37 : part kit data 2 2 0 [48, 65, 260] (win p32_52 0 37) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_52 : [[48, 65, 260]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_52) (n:=37) (by decide +kernel) block3220_52_0_37) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_52Unit : (win reps3 52 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 52 1 = [[48, 65, 260]] by decide +kernel]
  exact head3220_52
theorem block3220_53_0_30 : part kit data 2 2 0 [48, 192, 257] (win p32_53 0 30) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_53 : [[48, 192, 257]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_53) (n:=30) (by decide +kernel) block3220_53_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_53Unit : (win reps3 53 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 53 1 = [[48, 192, 257]] by decide +kernel]
  exact head3220_53
theorem block3220_54_0_35 : part kit data 2 2 0 [65, 132, 258] (win p32_54 0 35) 374140137239408457316979030054045088617242155810813 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_54_35_36 : part kit data 2 2 0 [65, 132, 258] (win p32_54 35 1) 2972957510136373182003359565547278955849529164426 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_54Join_0_36 : part kit data 2 2 0 [65, 132, 258] (win p32_54 0 36) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=35) (m:=1) block3220_54_0_35 block3220_54_35_36 (by decide +kernel)
theorem head3220_54 : [[65, 132, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_54) (n:=36) (by decide +kernel) block3220_54Join_0_36) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_54Unit : (win reps3 54 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 54 1 = [[65, 132, 258]] by decide +kernel]
  exact head3220_54
theorem block3220_55_0_31 : part kit data 2 2 0 [65, 160, 258] (win p32_55 0 31) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_55 : [[65, 160, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_55) (n:=31) (by decide +kernel) block3220_55_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_55Unit : (win reps3 55 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 55 1 = [[65, 160, 258]] by decide +kernel]
  exact head3220_55

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_56_0_37 : part kit data 2 2 0 [65, 160, 260] (win p32_56 0 37) 373779043747378421330592395967189382277004747866111 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_56_37_38 : part kit data 2 2 0 [65, 160, 260] (win p32_56 37 1) 9134386191553288488145656509061151878287793848320 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_56Join_0_38 : part kit data 2 2 0 [65, 160, 260] (win p32_56 0 38) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=37) (m:=1) block3220_56_0_37 block3220_56_37_38 (by decide +kernel)
theorem head3220_56 : [[65, 160, 260]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_56) (n:=38) (by decide +kernel) block3220_56Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_56Unit : (win reps3 56 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 56 1 = [[65, 160, 260]] by decide +kernel]
  exact head3220_56
theorem block3220_57_0_32 : part kit data 2 2 0 [80, 160, 257] (win p32_57 0 32) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_57 : [[80, 160, 257]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_57) (n:=32) (by decide +kernel) block3220_57_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_57Unit : (win reps3 57 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 57 1 = [[80, 160, 257]] by decide +kernel]
  exact head3220_57

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book3220Join_1_3 : (win reps3 1 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head3220_1Unit head3220_2Unit
theorem book3220Join_0_3 : (win reps3 0 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head3220_0Unit book3220Join_1_3
theorem book3220Join_3_5 : (win reps3 3 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=3) (n:=1) (m:=1) head3220_3Unit head3220_4Unit
theorem book3220Join_5_7 : (win reps3 5 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=5) (n:=1) (m:=1) head3220_5Unit head3220_6Unit
theorem book3220Join_3_7 : (win reps3 3 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=3) (n:=2) (m:=2) book3220Join_3_5 book3220Join_5_7
theorem book3220Join_0_7 : (win reps3 0 7).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=0) (n:=3) (m:=4) book3220Join_0_3 book3220Join_3_7
theorem book3220Join_8_10 : (win reps3 8 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=8) (n:=1) (m:=1) head3220_8Unit head3220_9Unit
theorem book3220Join_7_10 : (win reps3 7 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=7) (n:=1) (m:=2) head3220_7Unit book3220Join_8_10
theorem book3220Join_10_12 : (win reps3 10 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=10) (n:=1) (m:=1) head3220_10Unit head3220_11Unit
theorem book3220Join_12_14 : (win reps3 12 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=12) (n:=1) (m:=1) head3220_12Unit head3220_13Unit
theorem book3220Join_10_14 : (win reps3 10 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=10) (n:=2) (m:=2) book3220Join_10_12 book3220Join_12_14
theorem book3220Join_7_14 : (win reps3 7 7).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=7) (n:=3) (m:=4) book3220Join_7_10 book3220Join_10_14
theorem book3220Join_0_14 : (win reps3 0 14).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=0) (n:=7) (m:=7) book3220Join_0_7 book3220Join_7_14
theorem book3220Join_15_17 : (win reps3 15 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=15) (n:=1) (m:=1) head3220_15Unit head3220_16Unit
theorem book3220Join_14_17 : (win reps3 14 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=14) (n:=1) (m:=2) head3220_14Unit book3220Join_15_17
theorem book3220Join_17_19 : (win reps3 17 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=17) (n:=1) (m:=1) head3220_17Unit head3220_18Unit
theorem book3220Join_19_21 : (win reps3 19 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=19) (n:=1) (m:=1) head3220_19Unit head3220_20Unit
theorem book3220Join_17_21 : (win reps3 17 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=17) (n:=2) (m:=2) book3220Join_17_19 book3220Join_19_21
theorem book3220Join_14_21 : (win reps3 14 7).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=14) (n:=3) (m:=4) book3220Join_14_17 book3220Join_17_21
theorem book3220Join_21_23 : (win reps3 21 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=21) (n:=1) (m:=1) head3220_21Unit head3220_22Unit
theorem book3220Join_23_25 : (win reps3 23 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=23) (n:=1) (m:=1) head3220_23Unit head3220_24Unit
theorem book3220Join_21_25 : (win reps3 21 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=21) (n:=2) (m:=2) book3220Join_21_23 book3220Join_23_25
theorem book3220Join_25_27 : (win reps3 25 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=25) (n:=1) (m:=1) head3220_25Unit head3220_26Unit
theorem book3220Join_27_29 : (win reps3 27 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=27) (n:=1) (m:=1) head3220_27Unit head3220_28Unit
theorem book3220Join_25_29 : (win reps3 25 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=25) (n:=2) (m:=2) book3220Join_25_27 book3220Join_27_29
theorem book3220Join_21_29 : (win reps3 21 8).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=21) (n:=4) (m:=4) book3220Join_21_25 book3220Join_25_29
theorem book3220Join_14_29 : (win reps3 14 15).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=14) (n:=7) (m:=8) book3220Join_14_21 book3220Join_21_29
theorem book3220Join_0_29 : (win reps3 0 29).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=0) (n:=14) (m:=15) book3220Join_0_14 book3220Join_14_29
theorem book3220Join_30_32 : (win reps3 30 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=30) (n:=1) (m:=1) head3220_30Unit head3220_31Unit
theorem book3220Join_29_32 : (win reps3 29 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=29) (n:=1) (m:=2) head3220_29Unit book3220Join_30_32
theorem book3220Join_32_34 : (win reps3 32 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=32) (n:=1) (m:=1) head3220_32Unit head3220_33Unit
theorem book3220Join_34_36 : (win reps3 34 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=34) (n:=1) (m:=1) head3220_34Unit head3220_35Unit
theorem book3220Join_32_36 : (win reps3 32 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=32) (n:=2) (m:=2) book3220Join_32_34 book3220Join_34_36
theorem book3220Join_29_36 : (win reps3 29 7).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=29) (n:=3) (m:=4) book3220Join_29_32 book3220Join_32_36
theorem book3220Join_37_39 : (win reps3 37 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=37) (n:=1) (m:=1) head3220_37Unit head3220_38Unit
theorem book3220Join_36_39 : (win reps3 36 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=36) (n:=1) (m:=2) head3220_36Unit book3220Join_37_39
theorem book3220Join_39_41 : (win reps3 39 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=39) (n:=1) (m:=1) head3220_39Unit head3220_40Unit
theorem book3220Join_41_43 : (win reps3 41 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=41) (n:=1) (m:=1) head3220_41Unit head3220_42Unit
theorem book3220Join_39_43 : (win reps3 39 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=39) (n:=2) (m:=2) book3220Join_39_41 book3220Join_41_43
theorem book3220Join_36_43 : (win reps3 36 7).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=36) (n:=3) (m:=4) book3220Join_36_39 book3220Join_39_43
theorem book3220Join_29_43 : (win reps3 29 14).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=29) (n:=7) (m:=7) book3220Join_29_36 book3220Join_36_43
theorem book3220Join_44_46 : (win reps3 44 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=44) (n:=1) (m:=1) head3220_44Unit head3220_45Unit
theorem book3220Join_43_46 : (win reps3 43 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=43) (n:=1) (m:=2) head3220_43Unit book3220Join_44_46
theorem book3220Join_46_48 : (win reps3 46 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=46) (n:=1) (m:=1) head3220_46Unit head3220_47Unit
theorem book3220Join_48_50 : (win reps3 48 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=48) (n:=1) (m:=1) head3220_48Unit head3220_49Unit
theorem book3220Join_46_50 : (win reps3 46 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=46) (n:=2) (m:=2) book3220Join_46_48 book3220Join_48_50
theorem book3220Join_43_50 : (win reps3 43 7).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=43) (n:=3) (m:=4) book3220Join_43_46 book3220Join_46_50
theorem book3220Join_50_52 : (win reps3 50 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=50) (n:=1) (m:=1) head3220_50Unit head3220_51Unit
theorem book3220Join_52_54 : (win reps3 52 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=52) (n:=1) (m:=1) head3220_52Unit head3220_53Unit
theorem book3220Join_50_54 : (win reps3 50 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=50) (n:=2) (m:=2) book3220Join_50_52 book3220Join_52_54
theorem book3220Join_54_56 : (win reps3 54 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=54) (n:=1) (m:=1) head3220_54Unit head3220_55Unit
theorem book3220Join_56_58 : (win reps3 56 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=56) (n:=1) (m:=1) head3220_56Unit head3220_57Unit
theorem book3220Join_54_58 : (win reps3 54 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=54) (n:=2) (m:=2) book3220Join_54_56 book3220Join_56_58
theorem book3220Join_50_58 : (win reps3 50 8).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=50) (n:=4) (m:=4) book3220Join_50_54 book3220Join_54_58
theorem book3220Join_43_58 : (win reps3 43 15).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=43) (n:=7) (m:=8) book3220Join_43_50 book3220Join_50_58
theorem book3220Join_29_58 : (win reps3 29 29).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=29) (n:=14) (m:=15) book3220Join_29_43 book3220Join_43_58
theorem book3220Join_0_58 : (win reps3 0 58).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=0) (n:=29) (m:=29) book3220Join_0_29 book3220Join_29_58
theorem book3220 : (kit.heads 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  endAll (xs:=reps3) (n:=58) (by decide +kernel) book3220Join_0_58

end EFL13M33Three.QuadNine.OddFour.Tables.Y3
