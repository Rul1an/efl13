module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY5G11
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section
set_option Elab.async false

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4300_0_0_10 : part kit data 3 0 0 [3, 12, 48, 192] (win p43_0 0 10) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_0 : [[3, 12, 48, 192]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_0) (n:=10) (by decide +kernel) block4300_0_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_0Unit : (win reps4 0 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 0 1 = [[3, 12, 48, 192]] by decide +kernel]
  exact head4300_0
theorem block4300_1_0_9 : part kit data 3 0 0 [3, 12, 144, 288] (win p43_1 0 9) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_1 : [[3, 12, 144, 288]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_1) (n:=9) (by decide +kernel) block4300_1_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_1Unit : (win reps4 1 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 1 1 = [[3, 12, 144, 288]] by decide +kernel]
  exact head4300_1
theorem block4300_2_0_9 : part kit data 3 0 0 [3, 12, 192, 288] (win p43_2 0 9) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_2 : [[3, 12, 192, 288]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_2) (n:=9) (by decide +kernel) block4300_2_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_2Unit : (win reps4 2 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 2 1 = [[3, 12, 192, 288]] by decide +kernel]
  exact head4300_2
theorem block4300_3_0_9 : part kit data 3 0 0 [3, 24, 36, 192] (win p43_3 0 9) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_3 : [[3, 24, 36, 192]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_3) (n:=9) (by decide +kernel) block4300_3_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_3Unit : (win reps4 3 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 3 1 = [[3, 24, 36, 192]] by decide +kernel]
  exact head4300_3
theorem block4300_4_0_9 : part kit data 3 0 0 [3, 24, 192, 288] (win p43_4 0 9) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_4 : [[3, 24, 192, 288]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_4) (n:=9) (by decide +kernel) block4300_4_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_4Unit : (win reps4 4 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 4 1 = [[3, 24, 192, 288]] by decide +kernel]
  exact head4300_4
theorem block4300_5_0_10 : part kit data 3 0 0 [3, 36, 72, 144] (win p43_5 0 10) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_5 : [[3, 36, 72, 144]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_5) (n:=10) (by decide +kernel) block4300_5_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_5Unit : (win reps4 5 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 5 1 = [[3, 36, 72, 144]] by decide +kernel]
  exact head4300_5
theorem block4300_6_0_9 : part kit data 3 0 0 [3, 36, 144, 264] (win p43_6 0 9) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_6 : [[3, 36, 144, 264]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_6) (n:=9) (by decide +kernel) block4300_6_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_6Unit : (win reps4 6 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 6 1 = [[3, 36, 144, 264]] by decide +kernel]
  exact head4300_6
theorem block4300_7_0_9 : part kit data 3 0 0 [3, 36, 192, 264] (win p43_7 0 9) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_7 : [[3, 36, 192, 264]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_7) (n:=9) (by decide +kernel) block4300_7_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_7Unit : (win reps4 7 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 7 1 = [[3, 36, 192, 264]] by decide +kernel]
  exact head4300_7

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4300_8_0_10 : part kit data 3 0 0 [3, 48, 192, 264] (win p43_8 0 10) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_8 : [[3, 48, 192, 264]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_8) (n:=10) (by decide +kernel) block4300_8_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_8Unit : (win reps4 8 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 8 1 = [[3, 48, 192, 264]] by decide +kernel]
  exact head4300_8
theorem block4300_9_0_9 : part kit data 3 0 0 [6, 24, 33, 192] (win p43_9 0 9) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_9 : [[6, 24, 33, 192]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_9) (n:=9) (by decide +kernel) block4300_9_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_9Unit : (win reps4 9 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 9 1 = [[6, 24, 33, 192]] by decide +kernel]
  exact head4300_9
theorem block4300_10_0_10 : part kit data 3 0 0 [6, 24, 192, 288] (win p43_10 0 10) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_10 : [[6, 24, 192, 288]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_10) (n:=10) (by decide +kernel) block4300_10_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_10Unit : (win reps4 10 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 10 1 = [[6, 24, 192, 288]] by decide +kernel]
  exact head4300_10
theorem block4300_11_0_9 : part kit data 3 0 0 [6, 33, 72, 144] (win p43_11 0 9) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_11 : [[6, 33, 72, 144]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_11) (n:=9) (by decide +kernel) block4300_11_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_11Unit : (win reps4 11 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 11 1 = [[6, 33, 72, 144]] by decide +kernel]
  exact head4300_11
theorem block4300_12_0_10 : part kit data 3 0 0 [6, 33, 144, 264] (win p43_12 0 10) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_12 : [[6, 33, 144, 264]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_12) (n:=10) (by decide +kernel) block4300_12_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_12Unit : (win reps4 12 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 12 1 = [[6, 33, 144, 264]] by decide +kernel]
  exact head4300_12
theorem block4300_13_0_10 : part kit data 3 0 0 [6, 33, 192, 264] (win p43_13 0 10) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_13 : [[6, 33, 192, 264]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_13) (n:=10) (by decide +kernel) block4300_13_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_13Unit : (win reps4 13 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 13 1 = [[6, 33, 192, 264]] by decide +kernel]
  exact head4300_13
theorem block4300_14_0_11 : part kit data 3 0 0 [6, 48, 192, 264] (win p43_14 0 11) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_14 : [[6, 48, 192, 264]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_14) (n:=11) (by decide +kernel) block4300_14_0_11) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_14Unit : (win reps4 14 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 14 1 = [[6, 48, 192, 264]] by decide +kernel]
  exact head4300_14
theorem block4300_15_0_9 : part kit data 3 0 0 [10, 20, 33, 192] (win p43_15 0 9) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_15 : [[10, 20, 33, 192]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_15) (n:=9) (by decide +kernel) block4300_15_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_15Unit : (win reps4 15 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 15 1 = [[10, 20, 33, 192]] by decide +kernel]
  exact head4300_15

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4300_16_0_10 : part kit data 3 0 0 [10, 20, 65, 288] (win p43_16 0 10) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_16 : [[10, 20, 65, 288]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_16) (n:=10) (by decide +kernel) block4300_16_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_16Unit : (win reps4 16 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 16 1 = [[10, 20, 65, 288]] by decide +kernel]
  exact head4300_16
theorem block4300_17_0_10 : part kit data 3 0 0 [10, 20, 192, 288] (win p43_17 0 10) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_17 : [[10, 20, 192, 288]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_17) (n:=10) (by decide +kernel) block4300_17_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_17Unit : (win reps4 17 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 17 1 = [[10, 20, 192, 288]] by decide +kernel]
  exact head4300_17
theorem block4300_18_0_10 : part kit data 3 0 0 [10, 33, 68, 144] (win p43_18 0 10) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_18 : [[10, 33, 68, 144]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_18) (n:=10) (by decide +kernel) block4300_18_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_18Unit : (win reps4 18 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 18 1 = [[10, 33, 68, 144]] by decide +kernel]
  exact head4300_18
theorem block4300_19_0_9 : part kit data 3 0 0 [10, 36, 65, 144] (win p43_19 0 9) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_19 : [[10, 36, 65, 144]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_19) (n:=9) (by decide +kernel) block4300_19_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_19Unit : (win reps4 19 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 19 1 = [[10, 36, 65, 144]] by decide +kernel]
  exact head4300_19
theorem block4300_20_0_9 : part kit data 3 0 0 [10, 36, 144, 257] (win p43_20 0 9) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_20 : [[10, 36, 144, 257]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_20) (n:=9) (by decide +kernel) block4300_20_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_20Unit : (win reps4 20 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 20 1 = [[10, 36, 144, 257]] by decide +kernel]
  exact head4300_20
theorem block4300_21_0_8 : part kit data 3 0 0 [10, 36, 192, 257] (win p43_21 0 8) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_21 : [[10, 36, 192, 257]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_21) (n:=8) (by decide +kernel) block4300_21_0_8) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_21Unit : (win reps4 21 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 21 1 = [[10, 36, 192, 257]] by decide +kernel]
  exact head4300_21
theorem block4300_22_0_11 : part kit data 3 0 0 [10, 65, 144, 288] (win p43_22 0 11) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_22 : [[10, 65, 144, 288]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_22) (n:=11) (by decide +kernel) block4300_22_0_11) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_22Unit : (win reps4 22 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 22 1 = [[10, 65, 144, 288]] by decide +kernel]
  exact head4300_22
theorem block4300_23_0_9 : part kit data 3 0 0 [10, 68, 144, 257] (win p43_23 0 9) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_23 : [[10, 68, 144, 257]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_23) (n:=9) (by decide +kernel) block4300_23_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_23Unit : (win reps4 23 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 23 1 = [[10, 68, 144, 257]] by decide +kernel]
  exact head4300_23

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4300_24_0_10 : part kit data 3 0 0 [10, 68, 144, 288] (win p43_24 0 10) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_24 : [[10, 68, 144, 288]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_24) (n:=10) (by decide +kernel) block4300_24_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_24Unit : (win reps4 24 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 24 1 = [[10, 68, 144, 288]] by decide +kernel]
  exact head4300_24
theorem block4300_25_0_11 : part kit data 3 0 0 [33, 68, 130, 264] (win p43_25 0 11) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_25 : [[33, 68, 130, 264]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_25) (n:=11) (by decide +kernel) block4300_25_0_11) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_25Unit : (win reps4 25 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 25 1 = [[33, 68, 130, 264]] by decide +kernel]
  exact head4300_25
theorem block4300_26_0_9 : part kit data 3 0 0 [33, 68, 144, 258] (win p43_26 0 9) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_26 : [[33, 68, 144, 258]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_26) (n:=9) (by decide +kernel) block4300_26_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_26Unit : (win reps4 26 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 26 1 = [[33, 68, 144, 258]] by decide +kernel]
  exact head4300_26
theorem block4300_27_0_8 : part kit data 3 0 0 [36, 72, 144, 258] (win p43_27 0 8) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_27 : [[36, 72, 144, 258]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_27) (n:=8) (by decide +kernel) block4300_27_0_8) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_27Unit : (win reps4 27 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 27 1 = [[36, 72, 144, 258]] by decide +kernel]
  exact head4300_27

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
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

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4210_0_0_10 : part kit data 2 1 0 [3, 12, 48, 192] (win p42_0 0 10) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_0 : [[3, 12, 48, 192]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_0) (n:=10) (by decide +kernel) block4210_0_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_0Unit : (win reps4 0 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 0 1 = [[3, 12, 48, 192]] by decide +kernel]
  exact head4210_0
theorem block4210_1_0_12 : part kit data 2 1 0 [3, 12, 144, 288] (win p42_1 0 12) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_1 : [[3, 12, 144, 288]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_1) (n:=12) (by decide +kernel) block4210_1_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_1Unit : (win reps4 1 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 1 1 = [[3, 12, 144, 288]] by decide +kernel]
  exact head4210_1
theorem block4210_2_0_9 : part kit data 2 1 0 [3, 12, 192, 288] (win p42_2 0 9) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_2 : [[3, 12, 192, 288]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_2) (n:=9) (by decide +kernel) block4210_2_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_2Unit : (win reps4 2 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 2 1 = [[3, 12, 192, 288]] by decide +kernel]
  exact head4210_2
theorem block4210_3_0_11 : part kit data 2 1 0 [3, 24, 36, 192] (win p42_3 0 11) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_3 : [[3, 24, 36, 192]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_3) (n:=11) (by decide +kernel) block4210_3_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_3Unit : (win reps4 3 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 3 1 = [[3, 24, 36, 192]] by decide +kernel]
  exact head4210_3
theorem block4210_4_0_12 : part kit data 2 1 0 [3, 24, 192, 288] (win p42_4 0 12) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_4 : [[3, 24, 192, 288]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_4) (n:=12) (by decide +kernel) block4210_4_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_4Unit : (win reps4 4 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 4 1 = [[3, 24, 192, 288]] by decide +kernel]
  exact head4210_4
theorem block4210_5_0_12 : part kit data 2 1 0 [3, 36, 72, 144] (win p42_5 0 12) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_5 : [[3, 36, 72, 144]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_5) (n:=12) (by decide +kernel) block4210_5_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_5Unit : (win reps4 5 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 5 1 = [[3, 36, 72, 144]] by decide +kernel]
  exact head4210_5
theorem block4210_6_0_9 : part kit data 2 1 0 [3, 36, 144, 264] (win p42_6 0 9) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_6 : [[3, 36, 144, 264]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_6) (n:=9) (by decide +kernel) block4210_6_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_6Unit : (win reps4 6 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 6 1 = [[3, 36, 144, 264]] by decide +kernel]
  exact head4210_6
theorem block4210_7_0_11 : part kit data 2 1 0 [3, 36, 192, 264] (win p42_7 0 11) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_7 : [[3, 36, 192, 264]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_7) (n:=11) (by decide +kernel) block4210_7_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_7Unit : (win reps4 7 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 7 1 = [[3, 36, 192, 264]] by decide +kernel]
  exact head4210_7

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4210_8_0_11 : part kit data 2 1 0 [3, 48, 192, 264] (win p42_8 0 11) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_8 : [[3, 48, 192, 264]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_8) (n:=11) (by decide +kernel) block4210_8_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_8Unit : (win reps4 8 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 8 1 = [[3, 48, 192, 264]] by decide +kernel]
  exact head4210_8
theorem block4210_9_0_12 : part kit data 2 1 0 [6, 24, 33, 192] (win p42_9 0 12) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_9 : [[6, 24, 33, 192]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_9) (n:=12) (by decide +kernel) block4210_9_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_9Unit : (win reps4 9 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 9 1 = [[6, 24, 33, 192]] by decide +kernel]
  exact head4210_9
theorem block4210_10_0_9 : part kit data 2 1 0 [6, 24, 192, 288] (win p42_10 0 9) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_10 : [[6, 24, 192, 288]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_10) (n:=9) (by decide +kernel) block4210_10_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_10Unit : (win reps4 10 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 10 1 = [[6, 24, 192, 288]] by decide +kernel]
  exact head4210_10
theorem block4210_11_0_10 : part kit data 2 1 0 [6, 33, 72, 144] (win p42_11 0 10) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_11 : [[6, 33, 72, 144]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_11) (n:=10) (by decide +kernel) block4210_11_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_11Unit : (win reps4 11 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 11 1 = [[6, 33, 72, 144]] by decide +kernel]
  exact head4210_11
theorem block4210_12_0_10 : part kit data 2 1 0 [6, 33, 144, 264] (win p42_12 0 10) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_12 : [[6, 33, 144, 264]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_12) (n:=10) (by decide +kernel) block4210_12_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_12Unit : (win reps4 12 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 12 1 = [[6, 33, 144, 264]] by decide +kernel]
  exact head4210_12
theorem block4210_13_0_13 : part kit data 2 1 0 [6, 33, 192, 264] (win p42_13 0 13) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_13 : [[6, 33, 192, 264]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_13) (n:=13) (by decide +kernel) block4210_13_0_13) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_13Unit : (win reps4 13 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 13 1 = [[6, 33, 192, 264]] by decide +kernel]
  exact head4210_13
theorem block4210_14_0_12 : part kit data 2 1 0 [6, 48, 192, 264] (win p42_14 0 12) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_14 : [[6, 48, 192, 264]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_14) (n:=12) (by decide +kernel) block4210_14_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_14Unit : (win reps4 14 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 14 1 = [[6, 48, 192, 264]] by decide +kernel]
  exact head4210_14
theorem block4210_15_0_9 : part kit data 2 1 0 [10, 20, 33, 192] (win p42_15 0 9) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_15 : [[10, 20, 33, 192]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_15) (n:=9) (by decide +kernel) block4210_15_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_15Unit : (win reps4 15 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 15 1 = [[10, 20, 33, 192]] by decide +kernel]
  exact head4210_15

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4210_16_0_13 : part kit data 2 1 0 [10, 20, 65, 288] (win p42_16 0 13) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_16 : [[10, 20, 65, 288]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_16) (n:=13) (by decide +kernel) block4210_16_0_13) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_16Unit : (win reps4 16 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 16 1 = [[10, 20, 65, 288]] by decide +kernel]
  exact head4210_16
theorem block4210_17_0_11 : part kit data 2 1 0 [10, 20, 192, 288] (win p42_17 0 11) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_17 : [[10, 20, 192, 288]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_17) (n:=11) (by decide +kernel) block4210_17_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_17Unit : (win reps4 17 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 17 1 = [[10, 20, 192, 288]] by decide +kernel]
  exact head4210_17
theorem block4210_18_0_10 : part kit data 2 1 0 [10, 33, 68, 144] (win p42_18 0 10) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_18 : [[10, 33, 68, 144]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_18) (n:=10) (by decide +kernel) block4210_18_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_18Unit : (win reps4 18 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 18 1 = [[10, 33, 68, 144]] by decide +kernel]
  exact head4210_18
theorem block4210_19_0_11 : part kit data 2 1 0 [10, 36, 65, 144] (win p42_19 0 11) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_19 : [[10, 36, 65, 144]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_19) (n:=11) (by decide +kernel) block4210_19_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_19Unit : (win reps4 19 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 19 1 = [[10, 36, 65, 144]] by decide +kernel]
  exact head4210_19
theorem block4210_20_0_11 : part kit data 2 1 0 [10, 36, 144, 257] (win p42_20 0 11) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_20 : [[10, 36, 144, 257]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_20) (n:=11) (by decide +kernel) block4210_20_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_20Unit : (win reps4 20 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 20 1 = [[10, 36, 144, 257]] by decide +kernel]
  exact head4210_20
theorem block4210_21_0_12 : part kit data 2 1 0 [10, 36, 192, 257] (win p42_21 0 12) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_21 : [[10, 36, 192, 257]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_21) (n:=12) (by decide +kernel) block4210_21_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_21Unit : (win reps4 21 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 21 1 = [[10, 36, 192, 257]] by decide +kernel]
  exact head4210_21
theorem block4210_22_0_12 : part kit data 2 1 0 [10, 65, 144, 288] (win p42_22 0 12) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_22 : [[10, 65, 144, 288]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_22) (n:=12) (by decide +kernel) block4210_22_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_22Unit : (win reps4 22 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 22 1 = [[10, 65, 144, 288]] by decide +kernel]
  exact head4210_22
theorem block4210_23_0_11 : part kit data 2 1 0 [10, 68, 144, 257] (win p42_23 0 11) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_23 : [[10, 68, 144, 257]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_23) (n:=11) (by decide +kernel) block4210_23_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_23Unit : (win reps4 23 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 23 1 = [[10, 68, 144, 257]] by decide +kernel]
  exact head4210_23

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4210_24_0_9 : part kit data 2 1 0 [10, 68, 144, 288] (win p42_24 0 9) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_24 : [[10, 68, 144, 288]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_24) (n:=9) (by decide +kernel) block4210_24_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_24Unit : (win reps4 24 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 24 1 = [[10, 68, 144, 288]] by decide +kernel]
  exact head4210_24
theorem block4210_25_0_11 : part kit data 2 1 0 [33, 68, 130, 264] (win p42_25 0 11) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_25 : [[33, 68, 130, 264]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_25) (n:=11) (by decide +kernel) block4210_25_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_25Unit : (win reps4 25 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 25 1 = [[33, 68, 130, 264]] by decide +kernel]
  exact head4210_25
theorem block4210_26_0_11 : part kit data 2 1 0 [33, 68, 144, 258] (win p42_26 0 11) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_26 : [[33, 68, 144, 258]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_26) (n:=11) (by decide +kernel) block4210_26_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_26Unit : (win reps4 26 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 26 1 = [[33, 68, 144, 258]] by decide +kernel]
  exact head4210_26
theorem block4210_27_0_12 : part kit data 2 1 0 [36, 72, 144, 258] (win p42_27 0 12) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_27 : [[36, 72, 144, 258]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_27) (n:=12) (by decide +kernel) block4210_27_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_27Unit : (win reps4 27 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 27 1 = [[36, 72, 144, 258]] by decide +kernel]
  exact head4210_27

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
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

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4111_0_0_6 : part kit data 1 1 1 [3, 12, 48, 192] (win p41_0 0 6) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_0 : [[3, 12, 48, 192]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_0) (n:=6) (by decide +kernel) block4111_0_0_6) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_0Unit : (win reps4 0 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 0 1 = [[3, 12, 48, 192]] by decide +kernel]
  exact head4111_0
theorem block4111_1_0_5 : part kit data 1 1 1 [3, 12, 144, 288] (win p41_1 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_1 : [[3, 12, 144, 288]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_1) (n:=5) (by decide +kernel) block4111_1_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_1Unit : (win reps4 1 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 1 1 = [[3, 12, 144, 288]] by decide +kernel]
  exact head4111_1
theorem block4111_2_0_5 : part kit data 1 1 1 [3, 12, 192, 288] (win p41_2 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_2 : [[3, 12, 192, 288]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_2) (n:=5) (by decide +kernel) block4111_2_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_2Unit : (win reps4 2 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 2 1 = [[3, 12, 192, 288]] by decide +kernel]
  exact head4111_2
theorem block4111_3_0_5 : part kit data 1 1 1 [3, 24, 36, 192] (win p41_3 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_3 : [[3, 24, 36, 192]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_3) (n:=5) (by decide +kernel) block4111_3_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_3Unit : (win reps4 3 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 3 1 = [[3, 24, 36, 192]] by decide +kernel]
  exact head4111_3
theorem block4111_4_0_4 : part kit data 1 1 1 [3, 24, 192, 288] (win p41_4 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_4 : [[3, 24, 192, 288]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_4) (n:=4) (by decide +kernel) block4111_4_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_4Unit : (win reps4 4 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 4 1 = [[3, 24, 192, 288]] by decide +kernel]
  exact head4111_4
theorem block4111_5_0_5 : part kit data 1 1 1 [3, 36, 72, 144] (win p41_5 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_5 : [[3, 36, 72, 144]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_5) (n:=5) (by decide +kernel) block4111_5_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_5Unit : (win reps4 5 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 5 1 = [[3, 36, 72, 144]] by decide +kernel]
  exact head4111_5
theorem block4111_6_0_5 : part kit data 1 1 1 [3, 36, 144, 264] (win p41_6 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_6 : [[3, 36, 144, 264]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_6) (n:=5) (by decide +kernel) block4111_6_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_6Unit : (win reps4 6 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 6 1 = [[3, 36, 144, 264]] by decide +kernel]
  exact head4111_6
theorem block4111_7_0_6 : part kit data 1 1 1 [3, 36, 192, 264] (win p41_7 0 6) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_7 : [[3, 36, 192, 264]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_7) (n:=6) (by decide +kernel) block4111_7_0_6) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_7Unit : (win reps4 7 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 7 1 = [[3, 36, 192, 264]] by decide +kernel]
  exact head4111_7

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4111_8_0_6 : part kit data 1 1 1 [3, 48, 192, 264] (win p41_8 0 6) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_8 : [[3, 48, 192, 264]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_8) (n:=6) (by decide +kernel) block4111_8_0_6) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_8Unit : (win reps4 8 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 8 1 = [[3, 48, 192, 264]] by decide +kernel]
  exact head4111_8
theorem block4111_9_0_5 : part kit data 1 1 1 [6, 24, 33, 192] (win p41_9 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_9 : [[6, 24, 33, 192]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_9) (n:=5) (by decide +kernel) block4111_9_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_9Unit : (win reps4 9 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 9 1 = [[6, 24, 33, 192]] by decide +kernel]
  exact head4111_9
theorem block4111_10_0_4 : part kit data 1 1 1 [6, 24, 192, 288] (win p41_10 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_10 : [[6, 24, 192, 288]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_10) (n:=4) (by decide +kernel) block4111_10_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_10Unit : (win reps4 10 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 10 1 = [[6, 24, 192, 288]] by decide +kernel]
  exact head4111_10
theorem block4111_11_0_5 : part kit data 1 1 1 [6, 33, 72, 144] (win p41_11 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_11 : [[6, 33, 72, 144]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_11) (n:=5) (by decide +kernel) block4111_11_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_11Unit : (win reps4 11 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 11 1 = [[6, 33, 72, 144]] by decide +kernel]
  exact head4111_11
theorem block4111_12_0_6 : part kit data 1 1 1 [6, 33, 144, 264] (win p41_12 0 6) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_12 : [[6, 33, 144, 264]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_12) (n:=6) (by decide +kernel) block4111_12_0_6) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_12Unit : (win reps4 12 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 12 1 = [[6, 33, 144, 264]] by decide +kernel]
  exact head4111_12
theorem block4111_13_0_5 : part kit data 1 1 1 [6, 33, 192, 264] (win p41_13 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_13 : [[6, 33, 192, 264]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_13) (n:=5) (by decide +kernel) block4111_13_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_13Unit : (win reps4 13 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 13 1 = [[6, 33, 192, 264]] by decide +kernel]
  exact head4111_13
theorem block4111_14_0_6 : part kit data 1 1 1 [6, 48, 192, 264] (win p41_14 0 6) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_14 : [[6, 48, 192, 264]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_14) (n:=6) (by decide +kernel) block4111_14_0_6) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_14Unit : (win reps4 14 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 14 1 = [[6, 48, 192, 264]] by decide +kernel]
  exact head4111_14
theorem block4111_15_0_5 : part kit data 1 1 1 [10, 20, 33, 192] (win p41_15 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_15 : [[10, 20, 33, 192]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_15) (n:=5) (by decide +kernel) block4111_15_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_15Unit : (win reps4 15 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 15 1 = [[10, 20, 33, 192]] by decide +kernel]
  exact head4111_15

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4111_16_0_8 : part kit data 1 1 1 [10, 20, 65, 288] (win p41_16 0 8) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_16 : [[10, 20, 65, 288]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_16) (n:=8) (by decide +kernel) block4111_16_0_8) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_16Unit : (win reps4 16 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 16 1 = [[10, 20, 65, 288]] by decide +kernel]
  exact head4111_16
theorem block4111_17_0_5 : part kit data 1 1 1 [10, 20, 192, 288] (win p41_17 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_17 : [[10, 20, 192, 288]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_17) (n:=5) (by decide +kernel) block4111_17_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_17Unit : (win reps4 17 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 17 1 = [[10, 20, 192, 288]] by decide +kernel]
  exact head4111_17
theorem block4111_18_0_5 : part kit data 1 1 1 [10, 33, 68, 144] (win p41_18 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_18 : [[10, 33, 68, 144]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_18) (n:=5) (by decide +kernel) block4111_18_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_18Unit : (win reps4 18 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 18 1 = [[10, 33, 68, 144]] by decide +kernel]
  exact head4111_18
theorem block4111_19_0_5 : part kit data 1 1 1 [10, 36, 65, 144] (win p41_19 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_19 : [[10, 36, 65, 144]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_19) (n:=5) (by decide +kernel) block4111_19_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_19Unit : (win reps4 19 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 19 1 = [[10, 36, 65, 144]] by decide +kernel]
  exact head4111_19
theorem block4111_20_0_5 : part kit data 1 1 1 [10, 36, 144, 257] (win p41_20 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_20 : [[10, 36, 144, 257]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_20) (n:=5) (by decide +kernel) block4111_20_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_20Unit : (win reps4 20 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 20 1 = [[10, 36, 144, 257]] by decide +kernel]
  exact head4111_20
theorem block4111_21_0_5 : part kit data 1 1 1 [10, 36, 192, 257] (win p41_21 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_21 : [[10, 36, 192, 257]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_21) (n:=5) (by decide +kernel) block4111_21_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_21Unit : (win reps4 21 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 21 1 = [[10, 36, 192, 257]] by decide +kernel]
  exact head4111_21
theorem block4111_22_0_6 : part kit data 1 1 1 [10, 65, 144, 288] (win p41_22 0 6) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_22 : [[10, 65, 144, 288]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_22) (n:=6) (by decide +kernel) block4111_22_0_6) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_22Unit : (win reps4 22 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 22 1 = [[10, 65, 144, 288]] by decide +kernel]
  exact head4111_22
theorem block4111_23_0_5 : part kit data 1 1 1 [10, 68, 144, 257] (win p41_23 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_23 : [[10, 68, 144, 257]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_23) (n:=5) (by decide +kernel) block4111_23_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_23Unit : (win reps4 23 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 23 1 = [[10, 68, 144, 257]] by decide +kernel]
  exact head4111_23

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4111_24_0_6 : part kit data 1 1 1 [10, 68, 144, 288] (win p41_24 0 6) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_24 : [[10, 68, 144, 288]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_24) (n:=6) (by decide +kernel) block4111_24_0_6) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_24Unit : (win reps4 24 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 24 1 = [[10, 68, 144, 288]] by decide +kernel]
  exact head4111_24
theorem block4111_25_0_6 : part kit data 1 1 1 [33, 68, 130, 264] (win p41_25 0 6) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_25 : [[33, 68, 130, 264]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_25) (n:=6) (by decide +kernel) block4111_25_0_6) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_25Unit : (win reps4 25 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 25 1 = [[33, 68, 130, 264]] by decide +kernel]
  exact head4111_25
theorem block4111_26_0_5 : part kit data 1 1 1 [33, 68, 144, 258] (win p41_26 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_26 : [[33, 68, 144, 258]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_26) (n:=5) (by decide +kernel) block4111_26_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_26Unit : (win reps4 26 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 26 1 = [[33, 68, 144, 258]] by decide +kernel]
  exact head4111_26
theorem block4111_27_0_6 : part kit data 1 1 1 [36, 72, 144, 258] (win p41_27 0 6) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_27 : [[36, 72, 144, 258]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_27) (n:=6) (by decide +kernel) block4111_27_0_6) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_27Unit : (win reps4 27 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 27 1 = [[36, 72, 144, 258]] by decide +kernel]
  exact head4111_27

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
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

end EFL13M33Three.QuadNine.OddFour.Tables.Y5
set_option Elab.async false

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_0_0_25 : part kit data 3 1 0 [3, 12, 48] (win p33_0 0 25) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_0 : [[3, 12, 48]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_0) (n:=25) (by decide +kernel) block3310_0_0_25) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_0Unit : (win reps3 0 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 0 1 = [[3, 12, 48]] by decide +kernel]
  exact head3310_0
theorem block3310_1_0_21 : part kit data 3 1 0 [3, 12, 144] (win p33_1 0 21) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_1 : [[3, 12, 144]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_1) (n:=21) (by decide +kernel) block3310_1_0_21) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_1Unit : (win reps3 1 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 1 1 = [[3, 12, 144]] by decide +kernel]
  exact head3310_1
theorem block3310_2_0_27 : part kit data 3 1 0 [3, 12, 192] (win p33_2 0 27) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_2 : [[3, 12, 192]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_2) (n:=27) (by decide +kernel) block3310_2_0_27) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_2Unit : (win reps3 2 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 2 1 = [[3, 12, 192]] by decide +kernel]
  exact head3310_2
theorem block3310_3_0_26 : part kit data 3 1 0 [3, 12, 288] (win p33_3 0 26) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_3 : [[3, 12, 288]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_3) (n:=26) (by decide +kernel) block3310_3_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_3Unit : (win reps3 3 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 3 1 = [[3, 12, 288]] by decide +kernel]
  exact head3310_3
theorem block3310_4_0_21 : part kit data 3 1 0 [3, 24, 36] (win p33_4 0 21) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_4 : [[3, 24, 36]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_4) (n:=21) (by decide +kernel) block3310_4_0_21) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_4Unit : (win reps3 4 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 4 1 = [[3, 24, 36]] by decide +kernel]
  exact head3310_4
theorem block3310_5_0_25 : part kit data 3 1 0 [3, 24, 192] (win p33_5 0 25) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_5 : [[3, 24, 192]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_5) (n:=25) (by decide +kernel) block3310_5_0_25) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_5Unit : (win reps3 5 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 5 1 = [[3, 24, 192]] by decide +kernel]
  exact head3310_5
theorem block3310_6_0_26 : part kit data 3 1 0 [3, 36, 72] (win p33_6 0 26) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_6 : [[3, 36, 72]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_6) (n:=26) (by decide +kernel) block3310_6_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_6Unit : (win reps3 6 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 6 1 = [[3, 36, 72]] by decide +kernel]
  exact head3310_6
theorem block3310_7_0_26 : part kit data 3 1 0 [3, 36, 144] (win p33_7 0 26) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_7 : [[3, 36, 144]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_7) (n:=26) (by decide +kernel) block3310_7_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_7Unit : (win reps3 7 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 7 1 = [[3, 36, 144]] by decide +kernel]
  exact head3310_7

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_8_0_28 : part kit data 3 1 0 [3, 36, 192] (win p33_8 0 28) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_8 : [[3, 36, 192]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_8) (n:=28) (by decide +kernel) block3310_8_0_28) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_8Unit : (win reps3 8 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 8 1 = [[3, 36, 192]] by decide +kernel]
  exact head3310_8
theorem block3310_9_0_22 : part kit data 3 1 0 [3, 36, 264] (win p33_9 0 22) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_9 : [[3, 36, 264]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_9) (n:=22) (by decide +kernel) block3310_9_0_22) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_9Unit : (win reps3 9 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 9 1 = [[3, 36, 264]] by decide +kernel]
  exact head3310_9
theorem block3310_10_0_26 : part kit data 3 1 0 [3, 48, 72] (win p33_10 0 26) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_10 : [[3, 48, 72]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_10) (n:=26) (by decide +kernel) block3310_10_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_10Unit : (win reps3 10 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 10 1 = [[3, 48, 72]] by decide +kernel]
  exact head3310_10
theorem block3310_11_0_26 : part kit data 3 1 0 [3, 48, 192] (win p33_11 0 26) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_11 : [[3, 48, 192]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_11) (n:=26) (by decide +kernel) block3310_11_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_11Unit : (win reps3 11 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 11 1 = [[3, 48, 192]] by decide +kernel]
  exact head3310_11
theorem block3310_12_0_27 : part kit data 3 1 0 [3, 48, 264] (win p33_12 0 27) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_12 : [[3, 48, 264]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_12) (n:=27) (by decide +kernel) block3310_12_0_27) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_12Unit : (win reps3 12 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 12 1 = [[3, 48, 264]] by decide +kernel]
  exact head3310_12
theorem block3310_13_0_24 : part kit data 3 1 0 [3, 144, 264] (win p33_13 0 24) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_13 : [[3, 144, 264]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_13) (n:=24) (by decide +kernel) block3310_13_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_13Unit : (win reps3 13 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 13 1 = [[3, 144, 264]] by decide +kernel]
  exact head3310_13
theorem block3310_14_0_33 : part kit data 3 1 0 [3, 144, 288] (win p33_14 0 33) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_14 : [[3, 144, 288]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_14) (n:=33) (by decide +kernel) block3310_14_0_33) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_14Unit : (win reps3 14 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 14 1 = [[3, 144, 288]] by decide +kernel]
  exact head3310_14
theorem block3310_15_0_29 : part kit data 3 1 0 [3, 192, 288] (win p33_15 0 29) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_15 : [[3, 192, 288]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_15) (n:=29) (by decide +kernel) block3310_15_0_29) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_15Unit : (win reps3 15 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 15 1 = [[3, 192, 288]] by decide +kernel]
  exact head3310_15

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_16_0_23 : part kit data 3 1 0 [6, 24, 33] (win p33_16 0 23) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_16 : [[6, 24, 33]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_16) (n:=23) (by decide +kernel) block3310_16_0_23) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_16Unit : (win reps3 16 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 16 1 = [[6, 24, 33]] by decide +kernel]
  exact head3310_16
theorem block3310_17_0_25 : part kit data 3 1 0 [6, 24, 192] (win p33_17 0 25) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_17 : [[6, 24, 192]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_17) (n:=25) (by decide +kernel) block3310_17_0_25) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_17Unit : (win reps3 17 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 17 1 = [[6, 24, 192]] by decide +kernel]
  exact head3310_17
theorem block3310_18_0_24 : part kit data 3 1 0 [6, 33, 72] (win p33_18 0 24) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_18 : [[6, 33, 72]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_18) (n:=24) (by decide +kernel) block3310_18_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_18Unit : (win reps3 18 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 18 1 = [[6, 33, 72]] by decide +kernel]
  exact head3310_18
theorem block3310_19_0_26 : part kit data 3 1 0 [6, 33, 144] (win p33_19 0 26) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_19 : [[6, 33, 144]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_19) (n:=26) (by decide +kernel) block3310_19_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_19Unit : (win reps3 19 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 19 1 = [[6, 33, 144]] by decide +kernel]
  exact head3310_19
theorem block3310_20_0_28 : part kit data 3 1 0 [6, 33, 192] (win p33_20 0 28) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_20 : [[6, 33, 192]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_20) (n:=28) (by decide +kernel) block3310_20_0_28) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_20Unit : (win reps3 20 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 20 1 = [[6, 33, 192]] by decide +kernel]
  exact head3310_20
theorem block3310_21_0_26 : part kit data 3 1 0 [6, 33, 264] (win p33_21 0 26) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_21 : [[6, 33, 264]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_21) (n:=26) (by decide +kernel) block3310_21_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_21Unit : (win reps3 21 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 21 1 = [[6, 33, 264]] by decide +kernel]
  exact head3310_21
theorem block3310_22_0_28 : part kit data 3 1 0 [6, 48, 72] (win p33_22 0 28) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_22 : [[6, 48, 72]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_22) (n:=28) (by decide +kernel) block3310_22_0_28) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_22Unit : (win reps3 22 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 22 1 = [[6, 48, 72]] by decide +kernel]
  exact head3310_22
theorem block3310_23_0_27 : part kit data 3 1 0 [6, 48, 192] (win p33_23 0 27) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_23 : [[6, 48, 192]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_23) (n:=27) (by decide +kernel) block3310_23_0_27) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_23Unit : (win reps3 23 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 23 1 = [[6, 48, 192]] by decide +kernel]
  exact head3310_23

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_24_0_30 : part kit data 3 1 0 [6, 48, 264] (win p33_24 0 30) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_24 : [[6, 48, 264]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_24) (n:=30) (by decide +kernel) block3310_24_0_30) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_24Unit : (win reps3 24 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 24 1 = [[6, 48, 264]] by decide +kernel]
  exact head3310_24
theorem block3310_25_0_29 : part kit data 3 1 0 [6, 192, 288] (win p33_25 0 29) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_25 : [[6, 192, 288]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_25) (n:=29) (by decide +kernel) block3310_25_0_29) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_25Unit : (win reps3 25 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 25 1 = [[6, 192, 288]] by decide +kernel]
  exact head3310_25
theorem block3310_26_0_21 : part kit data 3 1 0 [10, 20, 33] (win p33_26 0 21) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_26 : [[10, 20, 33]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_26) (n:=21) (by decide +kernel) block3310_26_0_21) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_26Unit : (win reps3 26 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 26 1 = [[10, 20, 33]] by decide +kernel]
  exact head3310_26
theorem block3310_27_0_24 : part kit data 3 1 0 [10, 20, 65] (win p33_27 0 24) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_27 : [[10, 20, 65]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_27) (n:=24) (by decide +kernel) block3310_27_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_27Unit : (win reps3 27 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 27 1 = [[10, 20, 65]] by decide +kernel]
  exact head3310_27
theorem block3310_28_0_25 : part kit data 3 1 0 [10, 20, 192] (win p33_28 0 25) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_28 : [[10, 20, 192]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_28) (n:=25) (by decide +kernel) block3310_28_0_25) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_28Unit : (win reps3 28 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 28 1 = [[10, 20, 192]] by decide +kernel]
  exact head3310_28
theorem block3310_29_0_27 : part kit data 3 1 0 [10, 20, 288] (win p33_29 0 27) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_29 : [[10, 20, 288]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_29) (n:=27) (by decide +kernel) block3310_29_0_27) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_29Unit : (win reps3 29 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 29 1 = [[10, 20, 288]] by decide +kernel]
  exact head3310_29
theorem block3310_30_0_25 : part kit data 3 1 0 [10, 33, 68] (win p33_30 0 25) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_30 : [[10, 33, 68]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_30) (n:=25) (by decide +kernel) block3310_30_0_25) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_30Unit : (win reps3 30 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 30 1 = [[10, 33, 68]] by decide +kernel]
  exact head3310_30
theorem block3310_31_0_24 : part kit data 3 1 0 [10, 33, 192] (win p33_31 0 24) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_31 : [[10, 33, 192]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_31) (n:=24) (by decide +kernel) block3310_31_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_31Unit : (win reps3 31 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 31 1 = [[10, 33, 192]] by decide +kernel]
  exact head3310_31

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_32_0_27 : part kit data 3 1 0 [10, 36, 65] (win p33_32 0 27) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_32 : [[10, 36, 65]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_32) (n:=27) (by decide +kernel) block3310_32_0_27) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_32Unit : (win reps3 32 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 32 1 = [[10, 36, 65]] by decide +kernel]
  exact head3310_32
theorem block3310_33_0_26 : part kit data 3 1 0 [10, 36, 129] (win p33_33 0 26) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_33 : [[10, 36, 129]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_33) (n:=26) (by decide +kernel) block3310_33_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_33Unit : (win reps3 33 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 33 1 = [[10, 36, 129]] by decide +kernel]
  exact head3310_33
theorem block3310_34_0_27 : part kit data 3 1 0 [10, 36, 144] (win p33_34 0 27) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_34 : [[10, 36, 144]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_34) (n:=27) (by decide +kernel) block3310_34_0_27) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_34Unit : (win reps3 34 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 34 1 = [[10, 36, 144]] by decide +kernel]
  exact head3310_34
theorem block3310_35_0_27 : part kit data 3 1 0 [10, 36, 192] (win p33_35 0 27) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_35 : [[10, 36, 192]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_35) (n:=27) (by decide +kernel) block3310_35_0_27) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_35Unit : (win reps3 35 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 35 1 = [[10, 36, 192]] by decide +kernel]
  exact head3310_35
theorem block3310_36_0_26 : part kit data 3 1 0 [10, 36, 257] (win p33_36 0 26) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_36 : [[10, 36, 257]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_36) (n:=26) (by decide +kernel) block3310_36_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_36Unit : (win reps3 36 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 36 1 = [[10, 36, 257]] by decide +kernel]
  exact head3310_36
theorem block3310_37_0_27 : part kit data 3 1 0 [10, 65, 144] (win p33_37 0 27) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_37 : [[10, 65, 144]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_37) (n:=27) (by decide +kernel) block3310_37_0_27) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_37Unit : (win reps3 37 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 37 1 = [[10, 65, 144]] by decide +kernel]
  exact head3310_37
theorem block3310_38_0_29 : part kit data 3 1 0 [10, 65, 288] (win p33_38 0 29) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_38 : [[10, 65, 288]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_38) (n:=29) (by decide +kernel) block3310_38_0_29) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_38Unit : (win reps3 38 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 38 1 = [[10, 65, 288]] by decide +kernel]
  exact head3310_38
theorem block3310_39_0_28 : part kit data 3 1 0 [10, 68, 144] (win p33_39 0 28) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_39 : [[10, 68, 144]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_39) (n:=28) (by decide +kernel) block3310_39_0_28) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_39Unit : (win reps3 39 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 39 1 = [[10, 68, 144]] by decide +kernel]
  exact head3310_39

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_40_0_23 : part kit data 3 1 0 [10, 68, 257] (win p33_40 0 23) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_40 : [[10, 68, 257]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_40) (n:=23) (by decide +kernel) block3310_40_0_23) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_40Unit : (win reps3 40 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 40 1 = [[10, 68, 257]] by decide +kernel]
  exact head3310_40
theorem block3310_41_0_31 : part kit data 3 1 0 [10, 68, 288] (win p33_41 0 31) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_41 : [[10, 68, 288]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_41) (n:=31) (by decide +kernel) block3310_41_0_31) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_41Unit : (win reps3 41 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 41 1 = [[10, 68, 288]] by decide +kernel]
  exact head3310_41
theorem block3310_42_0_29 : part kit data 3 1 0 [10, 192, 257] (win p33_42 0 29) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_42 : [[10, 192, 257]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_42) (n:=29) (by decide +kernel) block3310_42_0_29) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_42Unit : (win reps3 42 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 42 1 = [[10, 192, 257]] by decide +kernel]
  exact head3310_42
theorem block3310_43_0_33 : part kit data 3 1 0 [10, 192, 288] (win p33_43 0 33) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_43 : [[10, 192, 288]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_43) (n:=33) (by decide +kernel) block3310_43_0_33) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_43Unit : (win reps3 43 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 43 1 = [[10, 192, 288]] by decide +kernel]
  exact head3310_43
theorem block3310_44_0_27 : part kit data 3 1 0 [33, 68, 130] (win p33_44 0 27) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_44 : [[33, 68, 130]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_44) (n:=27) (by decide +kernel) block3310_44_0_27) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_44Unit : (win reps3 44 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 44 1 = [[33, 68, 130]] by decide +kernel]
  exact head3310_44
theorem block3310_45_0_26 : part kit data 3 1 0 [33, 68, 144] (win p33_45 0 26) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_45 : [[33, 68, 144]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_45) (n:=26) (by decide +kernel) block3310_45_0_26) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_45Unit : (win reps3 45 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 45 1 = [[33, 68, 144]] by decide +kernel]
  exact head3310_45
theorem block3310_46_0_27 : part kit data 3 1 0 [33, 68, 258] (win p33_46 0 27) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_46 : [[33, 68, 258]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_46) (n:=27) (by decide +kernel) block3310_46_0_27) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_46Unit : (win reps3 46 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 46 1 = [[33, 68, 258]] by decide +kernel]
  exact head3310_46
theorem block3310_47_0_29 : part kit data 3 1 0 [33, 68, 264] (win p33_47 0 29) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_47 : [[33, 68, 264]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_47) (n:=29) (by decide +kernel) block3310_47_0_29) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_47Unit : (win reps3 47 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 47 1 = [[33, 68, 264]] by decide +kernel]
  exact head3310_47

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_48_0_24 : part kit data 3 1 0 [33, 72, 130] (win p33_48 0 24) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_48 : [[33, 72, 130]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_48) (n:=24) (by decide +kernel) block3310_48_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_48Unit : (win reps3 48 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 48 1 = [[33, 72, 130]] by decide +kernel]
  exact head3310_48
theorem block3310_49_0_30 : part kit data 3 1 0 [33, 72, 258] (win p33_49 0 30) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_49 : [[33, 72, 258]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_49) (n:=30) (by decide +kernel) block3310_49_0_30) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_49Unit : (win reps3 49 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 49 1 = [[33, 72, 258]] by decide +kernel]
  exact head3310_49
theorem block3310_50_0_32 : part kit data 3 1 0 [33, 192, 258] (win p33_50 0 32) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_50 : [[33, 192, 258]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_50) (n:=32) (by decide +kernel) block3310_50_0_32) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_50Unit : (win reps3 50 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 50 1 = [[33, 192, 258]] by decide +kernel]
  exact head3310_50
theorem block3310_51_0_30 : part kit data 3 1 0 [36, 72, 130] (win p33_51 0 30) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_51 : [[36, 72, 130]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_51) (n:=30) (by decide +kernel) block3310_51_0_30) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_51Unit : (win reps3 51 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 51 1 = [[36, 72, 130]] by decide +kernel]
  exact head3310_51
theorem block3310_52_0_27 : part kit data 3 1 0 [36, 72, 144] (win p33_52 0 27) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_52 : [[36, 72, 144]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_52) (n:=27) (by decide +kernel) block3310_52_0_27) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_52Unit : (win reps3 52 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 52 1 = [[36, 72, 144]] by decide +kernel]
  exact head3310_52
theorem block3310_53_0_34 : part kit data 3 1 0 [36, 192, 258] (win p33_53 0 34) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_53 : [[36, 192, 258]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_53) (n:=34) (by decide +kernel) block3310_53_0_34) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_53Unit : (win reps3 53 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 53 1 = [[36, 192, 258]] by decide +kernel]
  exact head3310_53
theorem block3310_54_0_32 : part kit data 3 1 0 [36, 192, 264] (win p33_54 0 32) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_54 : [[36, 192, 264]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_54) (n:=32) (by decide +kernel) block3310_54_0_32) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_54Unit : (win reps3 54 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 54 1 = [[36, 192, 264]] by decide +kernel]
  exact head3310_54

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book3310Join_1_3 : (win reps3 1 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head3310_1Unit head3310_2Unit
theorem book3310Join_0_3 : (win reps3 0 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head3310_0Unit book3310Join_1_3
theorem book3310Join_4_6 : (win reps3 4 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=4) (n:=1) (m:=1) head3310_4Unit head3310_5Unit
theorem book3310Join_3_6 : (win reps3 3 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=3) (n:=1) (m:=2) head3310_3Unit book3310Join_4_6
theorem book3310Join_0_6 : (win reps3 0 6).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=0) (n:=3) (m:=3) book3310Join_0_3 book3310Join_3_6
theorem book3310Join_7_9 : (win reps3 7 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=7) (n:=1) (m:=1) head3310_7Unit head3310_8Unit
theorem book3310Join_6_9 : (win reps3 6 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=6) (n:=1) (m:=2) head3310_6Unit book3310Join_7_9
theorem book3310Join_9_11 : (win reps3 9 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=9) (n:=1) (m:=1) head3310_9Unit head3310_10Unit
theorem book3310Join_11_13 : (win reps3 11 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=11) (n:=1) (m:=1) head3310_11Unit head3310_12Unit
theorem book3310Join_9_13 : (win reps3 9 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=9) (n:=2) (m:=2) book3310Join_9_11 book3310Join_11_13
theorem book3310Join_6_13 : (win reps3 6 7).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=6) (n:=3) (m:=4) book3310Join_6_9 book3310Join_9_13
theorem book3310Join_0_13 : (win reps3 0 13).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=0) (n:=6) (m:=7) book3310Join_0_6 book3310Join_6_13
theorem book3310Join_14_16 : (win reps3 14 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=14) (n:=1) (m:=1) head3310_14Unit head3310_15Unit
theorem book3310Join_13_16 : (win reps3 13 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=13) (n:=1) (m:=2) head3310_13Unit book3310Join_14_16
theorem book3310Join_16_18 : (win reps3 16 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=16) (n:=1) (m:=1) head3310_16Unit head3310_17Unit
theorem book3310Join_18_20 : (win reps3 18 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=18) (n:=1) (m:=1) head3310_18Unit head3310_19Unit
theorem book3310Join_16_20 : (win reps3 16 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=16) (n:=2) (m:=2) book3310Join_16_18 book3310Join_18_20
theorem book3310Join_13_20 : (win reps3 13 7).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=13) (n:=3) (m:=4) book3310Join_13_16 book3310Join_16_20
theorem book3310Join_21_23 : (win reps3 21 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=21) (n:=1) (m:=1) head3310_21Unit head3310_22Unit
theorem book3310Join_20_23 : (win reps3 20 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=20) (n:=1) (m:=2) head3310_20Unit book3310Join_21_23
theorem book3310Join_23_25 : (win reps3 23 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=23) (n:=1) (m:=1) head3310_23Unit head3310_24Unit
theorem book3310Join_25_27 : (win reps3 25 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=25) (n:=1) (m:=1) head3310_25Unit head3310_26Unit
theorem book3310Join_23_27 : (win reps3 23 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=23) (n:=2) (m:=2) book3310Join_23_25 book3310Join_25_27
theorem book3310Join_20_27 : (win reps3 20 7).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=20) (n:=3) (m:=4) book3310Join_20_23 book3310Join_23_27
theorem book3310Join_13_27 : (win reps3 13 14).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=13) (n:=7) (m:=7) book3310Join_13_20 book3310Join_20_27
theorem book3310Join_0_27 : (win reps3 0 27).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=0) (n:=13) (m:=14) book3310Join_0_13 book3310Join_13_27
theorem book3310Join_28_30 : (win reps3 28 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=28) (n:=1) (m:=1) head3310_28Unit head3310_29Unit
theorem book3310Join_27_30 : (win reps3 27 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=27) (n:=1) (m:=2) head3310_27Unit book3310Join_28_30
theorem book3310Join_30_32 : (win reps3 30 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=30) (n:=1) (m:=1) head3310_30Unit head3310_31Unit
theorem book3310Join_32_34 : (win reps3 32 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=32) (n:=1) (m:=1) head3310_32Unit head3310_33Unit
theorem book3310Join_30_34 : (win reps3 30 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=30) (n:=2) (m:=2) book3310Join_30_32 book3310Join_32_34
theorem book3310Join_27_34 : (win reps3 27 7).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=27) (n:=3) (m:=4) book3310Join_27_30 book3310Join_30_34
theorem book3310Join_35_37 : (win reps3 35 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=35) (n:=1) (m:=1) head3310_35Unit head3310_36Unit
theorem book3310Join_34_37 : (win reps3 34 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=34) (n:=1) (m:=2) head3310_34Unit book3310Join_35_37
theorem book3310Join_37_39 : (win reps3 37 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=37) (n:=1) (m:=1) head3310_37Unit head3310_38Unit
theorem book3310Join_39_41 : (win reps3 39 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=39) (n:=1) (m:=1) head3310_39Unit head3310_40Unit
theorem book3310Join_37_41 : (win reps3 37 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=37) (n:=2) (m:=2) book3310Join_37_39 book3310Join_39_41
theorem book3310Join_34_41 : (win reps3 34 7).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=34) (n:=3) (m:=4) book3310Join_34_37 book3310Join_37_41
theorem book3310Join_27_41 : (win reps3 27 14).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=27) (n:=7) (m:=7) book3310Join_27_34 book3310Join_34_41
theorem book3310Join_42_44 : (win reps3 42 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=42) (n:=1) (m:=1) head3310_42Unit head3310_43Unit
theorem book3310Join_41_44 : (win reps3 41 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=41) (n:=1) (m:=2) head3310_41Unit book3310Join_42_44
theorem book3310Join_44_46 : (win reps3 44 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=44) (n:=1) (m:=1) head3310_44Unit head3310_45Unit
theorem book3310Join_46_48 : (win reps3 46 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=46) (n:=1) (m:=1) head3310_46Unit head3310_47Unit
theorem book3310Join_44_48 : (win reps3 44 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=44) (n:=2) (m:=2) book3310Join_44_46 book3310Join_46_48
theorem book3310Join_41_48 : (win reps3 41 7).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=41) (n:=3) (m:=4) book3310Join_41_44 book3310Join_44_48
theorem book3310Join_49_51 : (win reps3 49 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=49) (n:=1) (m:=1) head3310_49Unit head3310_50Unit
theorem book3310Join_48_51 : (win reps3 48 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=48) (n:=1) (m:=2) head3310_48Unit book3310Join_49_51
theorem book3310Join_51_53 : (win reps3 51 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=51) (n:=1) (m:=1) head3310_51Unit head3310_52Unit
theorem book3310Join_53_55 : (win reps3 53 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=53) (n:=1) (m:=1) head3310_53Unit head3310_54Unit
theorem book3310Join_51_55 : (win reps3 51 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=51) (n:=2) (m:=2) book3310Join_51_53 book3310Join_53_55
theorem book3310Join_48_55 : (win reps3 48 7).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=48) (n:=3) (m:=4) book3310Join_48_51 book3310Join_51_55
theorem book3310Join_41_55 : (win reps3 41 14).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=41) (n:=7) (m:=7) book3310Join_41_48 book3310Join_48_55
theorem book3310Join_27_55 : (win reps3 27 28).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=27) (n:=14) (m:=14) book3310Join_27_41 book3310Join_41_55
theorem book3310Join_0_55 : (win reps3 0 55).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=0) (n:=27) (m:=28) book3310Join_0_27 book3310Join_27_55
theorem book3310 : (kit.heads 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  endAll (xs:=reps3) (n:=55) (by decide +kernel) book3310Join_0_55

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_0_0_34 : part kit data 2 2 0 [3, 12, 48] (win p32_0 0 34) 11692013098647223345629478586172400431333136924671 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_0_34_35 : part kit data 2 2 0 [3, 12, 48] (win p32_0 34 1) 11692013142883931045391402591573955219611464239889 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_0Join_0_35 : part kit data 2 2 0 [3, 12, 48] (win p32_0 0 35) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=34) (m:=1) block3220_0_0_34 block3220_0_34_35 (by decide +kernel)
theorem head3220_0 : [[3, 12, 48]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_0) (n:=35) (by decide +kernel) block3220_0Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_0Unit : (win reps3 0 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 0 1 = [[3, 12, 48]] by decide +kernel]
  exact head3220_0
theorem block3220_1_0_29 : part kit data 2 2 0 [3, 12, 144] (win p32_1 0 29) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_1 : [[3, 12, 144]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_1) (n:=29) (by decide +kernel) block3220_1_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_1Unit : (win reps3 1 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 1 1 = [[3, 12, 144]] by decide +kernel]
  exact head3220_1
theorem block3220_2_0_35 : part kit data 2 2 0 [3, 12, 192] (win p32_2 0 35) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_2 : [[3, 12, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_2) (n:=35) (by decide +kernel) block3220_2_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_2Unit : (win reps3 2 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 2 1 = [[3, 12, 192]] by decide +kernel]
  exact head3220_2
theorem block3220_3_0_33 : part kit data 2 2 0 [3, 12, 288] (win p32_3 0 33) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_3 : [[3, 12, 288]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_3) (n:=33) (by decide +kernel) block3220_3_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_3Unit : (win reps3 3 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 3 1 = [[3, 12, 288]] by decide +kernel]
  exact head3220_3
theorem block3220_4_0_31 : part kit data 2 2 0 [3, 24, 36] (win p32_4 0 31) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_4 : [[3, 24, 36]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_4) (n:=31) (by decide +kernel) block3220_4_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_4Unit : (win reps3 4 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 4 1 = [[3, 24, 36]] by decide +kernel]
  exact head3220_4
theorem block3220_5_0_33 : part kit data 2 2 0 [3, 24, 192] (win p32_5 0 33) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_5 : [[3, 24, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_5) (n:=33) (by decide +kernel) block3220_5_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_5Unit : (win reps3 5 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 5 1 = [[3, 24, 192]] by decide +kernel]
  exact head3220_5
theorem block3220_6_0_33 : part kit data 2 2 0 [3, 36, 72] (win p32_6 0 33) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_6 : [[3, 36, 72]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_6) (n:=33) (by decide +kernel) block3220_6_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_6Unit : (win reps3 6 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 6 1 = [[3, 36, 72]] by decide +kernel]
  exact head3220_6
theorem block3220_7_0_31 : part kit data 2 2 0 [3, 36, 144] (win p32_7 0 31) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_7 : [[3, 36, 144]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_7) (n:=31) (by decide +kernel) block3220_7_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_7Unit : (win reps3 7 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 7 1 = [[3, 36, 144]] by decide +kernel]
  exact head3220_7

end EFL13M33Three.QuadNine.OddFour.Tables.Y5
set_option Elab.async false

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_8_0_31 : part kit data 2 2 0 [3, 36, 192] (win p32_8 0 31) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_8 : [[3, 36, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_8) (n:=31) (by decide +kernel) block3220_8_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_8Unit : (win reps3 8 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 8 1 = [[3, 36, 192]] by decide +kernel]
  exact head3220_8
theorem block3220_9_0_32 : part kit data 2 2 0 [3, 36, 264] (win p32_9 0 32) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_9 : [[3, 36, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_9) (n:=32) (by decide +kernel) block3220_9_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_9Unit : (win reps3 9 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 9 1 = [[3, 36, 264]] by decide +kernel]
  exact head3220_9
theorem block3220_10_0_35 : part kit data 2 2 0 [3, 48, 72] (win p32_10 0 35) 23132741400397403629700132849964326577045533360127 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_10_35_38 : part kit data 2 2 0 [3, 48, 72] (win p32_10 35 3) 257372901059341951423072045424128691772618146898 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_10Join_0_38 : part kit data 2 2 0 [3, 48, 72] (win p32_10 0 38) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=35) (m:=3) block3220_10_0_35 block3220_10_35_38 (by decide +kernel)
theorem head3220_10 : [[3, 48, 72]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_10) (n:=38) (by decide +kernel) block3220_10Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_10Unit : (win reps3 10 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 10 1 = [[3, 48, 72]] by decide +kernel]
  exact head3220_10
theorem block3220_11_0_34 : part kit data 2 2 0 [3, 48, 192] (win p32_11 0 34) 11548485502549480255090554778918275930558115610623 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_11_34_38 : part kit data 2 2 0 [3, 48, 192] (win p32_11 34 4) 11835719101727401784534624838606611279925507003733 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_11Join_0_38 : part kit data 2 2 0 [3, 48, 192] (win p32_11 0 38) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=34) (m:=4) block3220_11_0_34 block3220_11_34_38 (by decide +kernel)
theorem head3220_11 : [[3, 48, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_11) (n:=38) (by decide +kernel) block3220_11Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_11Unit : (win reps3 11 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 11 1 = [[3, 48, 192]] by decide +kernel]
  exact head3220_11
theorem block3220_12_0_31 : part kit data 2 2 0 [3, 48, 264] (win p32_12 0 31) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_12 : [[3, 48, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_12) (n:=31) (by decide +kernel) block3220_12_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_12Unit : (win reps3 12 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 12 1 = [[3, 48, 264]] by decide +kernel]
  exact head3220_12
theorem block3220_13_0_33 : part kit data 2 2 0 [3, 144, 264] (win p32_13 0 33) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_13 : [[3, 144, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_13) (n:=33) (by decide +kernel) block3220_13_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_13Unit : (win reps3 13 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 13 1 = [[3, 144, 264]] by decide +kernel]
  exact head3220_13
theorem block3220_14_0_35 : part kit data 2 2 0 [3, 144, 288] (win p32_14 0 35) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_14 : [[3, 144, 288]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_14) (n:=35) (by decide +kernel) block3220_14_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_14Unit : (win reps3 14 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 14 1 = [[3, 144, 288]] by decide +kernel]
  exact head3220_14
theorem block3220_15_0_33 : part kit data 2 2 0 [3, 192, 288] (win p32_15 0 33) 21922523166165634444598682694061266872945780703231 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_15_33_37 : part kit data 2 2 0 [3, 192, 288] (win p32_15 33 4) 13153519004492107933002176708977936943822338880814 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_15Join_0_37 : part kit data 2 2 0 [3, 192, 288] (win p32_15 0 37) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=33) (m:=4) block3220_15_0_33 block3220_15_33_37 (by decide +kernel)
theorem head3220_15 : [[3, 192, 288]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_15) (n:=37) (by decide +kernel) block3220_15Join_0_37) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_15Unit : (win reps3 15 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 15 1 = [[3, 192, 288]] by decide +kernel]
  exact head3220_15

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_16_0_34 : part kit data 2 2 0 [6, 24, 33] (win p32_16 0 34) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_16 : [[6, 24, 33]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_16) (n:=34) (by decide +kernel) block3220_16_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_16Unit : (win reps3 16 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 16 1 = [[6, 24, 33]] by decide +kernel]
  exact head3220_16
theorem block3220_17_0_32 : part kit data 2 2 0 [6, 24, 192] (win p32_17 0 32) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_17 : [[6, 24, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_17) (n:=32) (by decide +kernel) block3220_17_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_17Unit : (win reps3 17 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 17 1 = [[6, 24, 192]] by decide +kernel]
  exact head3220_17
theorem block3220_18_0_33 : part kit data 2 2 0 [6, 33, 72] (win p32_18 0 33) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_18 : [[6, 33, 72]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_18) (n:=33) (by decide +kernel) block3220_18_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_18Unit : (win reps3 18 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 18 1 = [[6, 33, 72]] by decide +kernel]
  exact head3220_18
theorem block3220_19_0_36 : part kit data 2 2 0 [6, 33, 144] (win p32_19 0 36) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_19 : [[6, 33, 144]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_19) (n:=36) (by decide +kernel) block3220_19_0_36) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_19Unit : (win reps3 19 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 19 1 = [[6, 33, 144]] by decide +kernel]
  exact head3220_19
theorem block3220_20_0_35 : part kit data 2 2 0 [6, 33, 192] (win p32_20 0 35) 10732902649148818224428672075625851613698683043839 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_20_35_38 : part kit data 2 2 0 [6, 33, 192] (win p32_20 35 3) 15574126824168571569510532069329941371544494941189 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_20Join_0_38 : part kit data 2 2 0 [6, 33, 192] (win p32_20 0 38) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=35) (m:=3) block3220_20_0_35 block3220_20_35_38 (by decide +kernel)
theorem head3220_20 : [[6, 33, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_20) (n:=38) (by decide +kernel) block3220_20Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_20Unit : (win reps3 20 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 20 1 = [[6, 33, 192]] by decide +kernel]
  exact head3220_20
theorem block3220_21_0_35 : part kit data 2 2 0 [6, 33, 264] (win p32_21 0 35) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_21 : [[6, 33, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_21) (n:=35) (by decide +kernel) block3220_21_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_21Unit : (win reps3 21 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 21 1 = [[6, 33, 264]] by decide +kernel]
  exact head3220_21
theorem block3220_22_0_34 : part kit data 2 2 0 [6, 48, 72] (win p32_22 0 34) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_22 : [[6, 48, 72]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_22) (n:=34) (by decide +kernel) block3220_22_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_22Unit : (win reps3 22 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 22 1 = [[6, 48, 72]] by decide +kernel]
  exact head3220_22
theorem block3220_23_0_34 : part kit data 2 2 0 [6, 48, 192] (win p32_23 0 34) 19364093867807316563765728747632934669426890375167 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_23_34_37 : part kit data 2 2 0 [6, 48, 192] (win p32_23 34 3) 4111276182841163863081837692279779018115253954752 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_23Join_0_37 : part kit data 2 2 0 [6, 48, 192] (win p32_23 0 37) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=34) (m:=3) block3220_23_0_34 block3220_23_34_37 (by decide +kernel)
theorem head3220_23 : [[6, 48, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_23) (n:=37) (by decide +kernel) block3220_23Join_0_37) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_23Unit : (win reps3 23 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 23 1 = [[6, 48, 192]] by decide +kernel]
  exact head3220_23

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_24_0_34 : part kit data 2 2 0 [6, 48, 264] (win p32_24 0 34) 23384026197294446691258957321099345073060098080767 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_24_34_35 : part kit data 2 2 0 [6, 48, 264] (win p32_24 34 1) 5577993639706606521609918568595657066545220 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_24Join_0_35 : part kit data 2 2 0 [6, 48, 264] (win p32_24 0 35) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=34) (m:=1) block3220_24_0_34 block3220_24_34_35 (by decide +kernel)
theorem head3220_24 : [[6, 48, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_24) (n:=35) (by decide +kernel) block3220_24Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_24Unit : (win reps3 24 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 24 1 = [[6, 48, 264]] by decide +kernel]
  exact head3220_24
theorem block3220_25_0_33 : part kit data 2 2 0 [6, 192, 288] (win p32_25 0 33) 23361084995750795114737017521590544702887052705791 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_25_33_39 : part kit data 2 2 0 [6, 192, 288] (win p32_25 33 6) 20758709326800283513081516468731253125635455694250 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_25Join_0_39 : part kit data 2 2 0 [6, 192, 288] (win p32_25 0 39) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=33) (m:=6) block3220_25_0_33 block3220_25_33_39 (by decide +kernel)
theorem head3220_25 : [[6, 192, 288]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_25) (n:=39) (by decide +kernel) block3220_25Join_0_39) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_25Unit : (win reps3 25 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 25 1 = [[6, 192, 288]] by decide +kernel]
  exact head3220_25
theorem block3220_26_0_32 : part kit data 2 2 0 [10, 20, 33] (win p32_26 0 32) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_26 : [[10, 20, 33]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_26) (n:=32) (by decide +kernel) block3220_26_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_26Unit : (win reps3 26 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 26 1 = [[10, 20, 33]] by decide +kernel]
  exact head3220_26
theorem block3220_27_0_36 : part kit data 2 2 0 [10, 20, 65] (win p32_27 0 36) 8769007036392267043857108968442420586510108590079 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_27_36_39 : part kit data 2 2 0 [10, 20, 65] (win p32_27 36 3) 14615019209902848434769057750991277617735488252929 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_27Join_0_39 : part kit data 2 2 0 [10, 20, 65] (win p32_27 0 39) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=36) (m:=3) block3220_27_0_36 block3220_27_36_39 (by decide +kernel)
theorem head3220_27 : [[10, 20, 65]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_27) (n:=39) (by decide +kernel) block3220_27Join_0_39) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_27Unit : (win reps3 27 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 27 1 = [[10, 20, 65]] by decide +kernel]
  exact head3220_27
theorem block3220_28_0_32 : part kit data 2 2 0 [10, 20, 192] (win p32_28 0 32) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_28 : [[10, 20, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_28) (n:=32) (by decide +kernel) block3220_28_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_28Unit : (win reps3 28 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 28 1 = [[10, 20, 192]] by decide +kernel]
  exact head3220_28
theorem block3220_29_0_34 : part kit data 2 2 0 [10, 20, 288] (win p32_29 0 34) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_29 : [[10, 20, 288]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_29) (n:=34) (by decide +kernel) block3220_29_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_29Unit : (win reps3 29 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 29 1 = [[10, 20, 288]] by decide +kernel]
  exact head3220_29
theorem block3220_30_0_34 : part kit data 2 2 0 [10, 33, 68] (win p32_30 0 34) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_30 : [[10, 33, 68]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_30) (n:=34) (by decide +kernel) block3220_30_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_30Unit : (win reps3 30 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 30 1 = [[10, 33, 68]] by decide +kernel]
  exact head3220_30
theorem block3220_31_0_35 : part kit data 2 2 0 [10, 33, 192] (win p32_31 0 35) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_31 : [[10, 33, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_31) (n:=35) (by decide +kernel) block3220_31_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_31Unit : (win reps3 31 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 31 1 = [[10, 33, 192]] by decide +kernel]
  exact head3220_31

end EFL13M33Three.QuadNine.OddFour.Tables.Y5

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_32_0_31 : part kit data 2 2 0 [10, 36, 65] (win p32_32 0 31) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_32 : [[10, 36, 65]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_32) (n:=31) (by decide +kernel) block3220_32_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_32Unit : (win reps3 32 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 32 1 = [[10, 36, 65]] by decide +kernel]
  exact head3220_32
theorem block3220_33_0_34 : part kit data 2 2 0 [10, 36, 129] (win p32_33 0 34) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_33 : [[10, 36, 129]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_33) (n:=34) (by decide +kernel) block3220_33_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_33Unit : (win reps3 33 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 33 1 = [[10, 36, 129]] by decide +kernel]
  exact head3220_33
theorem block3220_34_0_34 : part kit data 2 2 0 [10, 36, 144] (win p32_34 0 34) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_34 : [[10, 36, 144]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_34) (n:=34) (by decide +kernel) block3220_34_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_34Unit : (win reps3 34 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 34 1 = [[10, 36, 144]] by decide +kernel]
  exact head3220_34
theorem block3220_35_0_36 : part kit data 2 2 0 [10, 36, 192] (win p32_35 0 36) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_35 : [[10, 36, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_35) (n:=36) (by decide +kernel) block3220_35_0_36) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_35Unit : (win reps3 35 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 35 1 = [[10, 36, 192]] by decide +kernel]
  exact head3220_35
theorem block3220_36_0_35 : part kit data 2 2 0 [10, 36, 257] (win p32_36 0 35) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_36 : [[10, 36, 257]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_36) (n:=35) (by decide +kernel) block3220_36_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_36Unit : (win reps3 36 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 36 1 = [[10, 36, 257]] by decide +kernel]
  exact head3220_36
theorem block3220_37_0_32 : part kit data 2 2 0 [10, 65, 144] (win p32_37 0 32) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_37 : [[10, 65, 144]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_37) (n:=32) (by decide +kernel) block3220_37_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_37Unit : (win reps3 37 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 37 1 = [[10, 65, 144]] by decide +kernel]
  exact head3220_37
theorem block3220_38_0_32 : part kit data 2 2 0 [10, 65, 288] (win p32_38 0 32) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_38 : [[10, 65, 288]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_38) (n:=32) (by decide +kernel) block3220_38_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_38Unit : (win reps3 38 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 38 1 = [[10, 65, 288]] by decide +kernel]
  exact head3220_38
theorem block3220_39_0_35 : part kit data 2 2 0 [10, 68, 144] (win p32_39 0 35) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_39 : [[10, 68, 144]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_39) (n:=35) (by decide +kernel) block3220_39_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_39Unit : (win reps3 39 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 39 1 = [[10, 68, 144]] by decide +kernel]
  exact head3220_39

end EFL13M33Three.QuadNine.OddFour.Tables.Y5
