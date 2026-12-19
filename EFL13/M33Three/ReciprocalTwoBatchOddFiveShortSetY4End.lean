module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY4G3
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY4G16
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY4G6
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY4G9
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY4G12
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePalette
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCellsY4End
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY4
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_16_0_16 : part kit data 2 2 1 [17, 66] (win p22_16 0 16) 39876757475639491332560417083671707647 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_16_16_20 : part kit data 2 2 1 [17, 66] (win p22_16 16 4) 3324986233631226300533203166003462694 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_16Join_0_20 : part kit data 2 2 1 [17, 66] (win p22_16 0 20) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=16) (m:=4) block2221_16_0_16 block2221_16_16_20 (by decide +kernel)
theorem head2221_16 : [[17, 66]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_16) (n:=20) (by decide +kernel) block2221_16Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_16Unit : (win reps2 16 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 16 1 = [[17, 66]] by decide +kernel]
  exact head2221_16
theorem block2221_17_0_15 : part kit data 2 2 1 [17, 68] (win p22_17 0 15) 37218383872074124122411869470229266431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_17_15_17 : part kit data 2 2 1 [17, 68] (win p22_17 15 2) 5316937385906222969578811247877423105 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_17Join_0_17 : part kit data 2 2 1 [17, 68] (win p22_17 0 17) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=15) (m:=2) block2221_17_0_15 block2221_17_15_17 (by decide +kernel)
theorem head2221_17 : [[17, 68]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_17) (n:=17) (by decide +kernel) block2221_17Join_0_17) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_17Unit : (win reps2 17 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 17 1 = [[17, 68]] by decide +kernel]
  exact head2221_17
theorem block2221_18_0_15 : part kit data 2 2 1 [17, 132] (win p22_18 0 15) 42524911271400238277664729613291192319 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_18_15_19 : part kit data 2 2 1 [17, 132] (win p22_18 15 4) 10644371614103273190131214777825268736 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_18Join_0_19 : part kit data 2 2 1 [17, 132] (win p22_18 0 19) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=15) (m:=4) block2221_18_0_15 block2221_18_15_19 (by decide +kernel)
theorem head2221_18 : [[17, 132]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_18) (n:=19) (by decide +kernel) block2221_18Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_18Unit : (win reps2 18 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 18 1 = [[17, 132]] by decide +kernel]
  exact head2221_18
theorem block2221_19_0_15 : part kit data 2 2 1 [17, 260] (win p22_19 0 15) 42535295865116098988655467226086767551 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_19_15_17 : part kit data 2 2 1 [17, 260] (win p22_19 15 2) 11301069608066684131627917221210096961 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_19Join_0_17 : part kit data 2 2 1 [17, 260] (win p22_19 0 17) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=15) (m:=2) block2221_19_0_15 block2221_19_15_17 (by decide +kernel)
theorem head2221_19 : [[17, 260]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_19) (n:=17) (by decide +kernel) block2221_19Join_0_17) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_19Unit : (win reps2 19 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 19 1 = [[17, 260]] by decide +kernel]
  exact head2221_19
theorem block2221_20_0_15 : part kit data 2 2 1 [33, 66] (win p22_20 0 15) 37218383881977644441306597138093834239 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_20_15_16 : part kit data 2 2 1 [33, 66] (win p22_20 15 1) 5316934800850477395056053076319272960 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_20Join_0_16 : part kit data 2 2 1 [33, 66] (win p22_20 0 16) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=15) (m:=1) block2221_20_0_15 block2221_20_15_16 (by decide +kernel)
theorem head2221_20 : [[33, 66]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_20) (n:=16) (by decide +kernel) block2221_20Join_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_20Unit : (win reps2 20 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 20 1 = [[33, 66]] by decide +kernel]
  exact head2221_20
theorem block2221_21_0_16 : part kit data 2 2 1 [33, 68] (win p22_21 0 16) 42369142360692433291649314548296450045 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_21_16_18 : part kit data 2 2 1 [33, 68] (win p22_21 16 2) 2825259365329204939953874475876884738 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_21Join_0_18 : part kit data 2 2 1 [33, 68] (win p22_21 0 18) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=16) (m:=2) block2221_21_0_16 block2221_21_16_18 (by decide +kernel)
theorem head2221_21 : [[33, 68]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_21) (n:=18) (by decide +kernel) block2221_21Join_0_18) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_21Unit : (win reps2 21 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 21 1 = [[33, 68]] by decide +kernel]
  exact head2221_21
theorem block2221_22_0_15 : part kit data 2 2 1 [33, 80] (win p22_22 0 15) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_22 : [[33, 80]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_22) (n:=15) (by decide +kernel) block2221_22_0_15) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_22Unit : (win reps2 22 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 22 1 = [[33, 80]] by decide +kernel]
  exact head2221_22
theorem block2221_23_0_15 : part kit data 2 2 1 [33, 132] (win p22_23 0 15) 42535295865117307932921814899427885055 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_23_15_17 : part kit data 2 2 1 [33, 132] (win p22_23 15 2) 22830254624409083623786367971337 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_23Join_0_17 : part kit data 2 2 1 [33, 132] (win p22_23 0 17) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=15) (m:=2) block2221_23_0_15 block2221_23_15_17 (by decide +kernel)
theorem head2221_23 : [[33, 132]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_23) (n:=17) (by decide +kernel) block2221_23Join_0_17) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_23Unit : (win reps2 23 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 23 1 = [[33, 132]] by decide +kernel]
  exact head2221_23

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY4

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY4
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_24_0_14 : part kit data 2 2 1 [33, 144] (win p22_24 0 14) 42524906161183756070721499737423312887 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_24_14_18 : part kit data 2 2 1 [33, 144] (win p22_24 14 4) 13485308097011027870319661611259977 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_24Join_0_18 : part kit data 2 2 1 [33, 144] (win p22_24 0 18) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=14) (m:=4) block2221_24_0_14 block2221_24_14_18 (by decide +kernel)
theorem head2221_24 : [[33, 144]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_24) (n:=18) (by decide +kernel) block2221_24Join_0_18) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_24Unit : (win reps2 24 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 24 1 = [[33, 144]] by decide +kernel]
  exact head2221_24
theorem block2221_25_0_16 : part kit data 2 2 1 [33, 260] (win p22_25 0 16) 42535295865117289043455894450388074495 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_25_16_17 : part kit data 2 2 1 [33, 260] (win p22_25 16 1) 633835028264803632401216438274 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_25Join_0_17 : part kit data 2 2 1 [33, 260] (win p22_25 0 17) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=16) (m:=1) block2221_25_0_16 block2221_25_16_17 (by decide +kernel)
theorem head2221_25 : [[33, 260]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_25) (n:=17) (by decide +kernel) block2221_25Join_0_17) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_25Unit : (win reps2 25 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 25 1 = [[33, 260]] by decide +kernel]
  exact head2221_25
theorem block2221_26_0_15 : part kit data 2 2 1 [36, 66] (win p22_26 0 15) 39875541799332842480198032385273462015 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_26_15_20 : part kit data 2 2 1 [36, 66] (win p22_26 15 5) 3324437265996463372072370746018534152 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_26Join_0_20 : part kit data 2 2 1 [36, 66] (win p22_26 0 20) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=15) (m:=5) block2221_26_0_15 block2221_26_15_20 (by decide +kernel)
theorem head2221_26 : [[36, 66]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_26) (n:=20) (by decide +kernel) block2221_26Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_26Unit : (win reps2 26 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 26 1 = [[36, 66]] by decide +kernel]
  exact head2221_26
theorem block2221_27_0_17 : part kit data 2 2 1 [36, 72] (win p22_27 0 17) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_27 : [[36, 72]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_27) (n:=17) (by decide +kernel) block2221_27_0_17) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_27Unit : (win reps2 27 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 27 1 = [[36, 72]] by decide +kernel]
  exact head2221_27
theorem block2221_28_0_15 : part kit data 2 2 1 [36, 80] (win p22_28 0 15) 42535295865117307932921790744596840447 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_28_15_16 : part kit data 2 2 1 [36, 80] (win p22_28 15 1) 309489732331978310820036608 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_28Join_0_16 : part kit data 2 2 1 [36, 80] (win p22_28 0 16) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=15) (m:=1) block2221_28_0_15 block2221_28_15_16 (by decide +kernel)
theorem head2221_28 : [[36, 80]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_28) (n:=16) (by decide +kernel) block2221_28Join_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_28Unit : (win reps2 28 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 28 1 = [[36, 80]] by decide +kernel]
  exact head2221_28
theorem block2221_29_0_15 : part kit data 2 2 1 [36, 264] (win p22_29 0 15) 42533830461023444099733695740065611775 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_29_15_17 : part kit data 2 2 1 [36, 264] (win p22_29 15 2) 1330815101340162582777295362136735744 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_29Join_0_17 : part kit data 2 2 1 [36, 264] (win p22_29 0 17) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=15) (m:=2) block2221_29_0_15 block2221_29_15_17 (by decide +kernel)
theorem head2221_29 : [[36, 264]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_29) (n:=17) (by decide +kernel) block2221_29Join_0_17) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_29Unit : (win reps2 29 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 29 1 = [[36, 264]] by decide +kernel]
  exact head2221_29
theorem block2221_30_0_14 : part kit data 2 2 1 [66, 129] (win p22_30 0 14) 34548893742119653911996078324644500479 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_30_14_25 : part kit data 2 2 1 [66, 129] (win p22_30 14 11) 9340403909875358158760661185948646435 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_30Join_0_25 : part kit data 2 2 1 [66, 129] (win p22_30 0 25) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=14) (m:=11) block2221_30_0_14 block2221_30_14_25 (by decide +kernel)
theorem head2221_30 : [[66, 129]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_30) (n:=25) (by decide +kernel) block2221_30Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_30Unit : (win reps2 30 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 30 1 = [[66, 129]] by decide +kernel]
  exact head2221_30
theorem block2221_31_0_15 : part kit data 2 2 1 [66, 132] (win p22_31 0 15) 42535294597466707704691852686221377407 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_31_15_17 : part kit data 2 2 1 [66, 132] (win p22_31 15 2) 2610105121828867165551298091156609 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_31Join_0_17 : part kit data 2 2 1 [66, 132] (win p22_31 0 17) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=15) (m:=2) block2221_31_0_15 block2221_31_15_17 (by decide +kernel)
theorem head2221_31 : [[66, 132]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_31) (n:=17) (by decide +kernel) block2221_31Join_0_17) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_31Unit : (win reps2 31 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 31 1 = [[66, 132]] by decide +kernel]
  exact head2221_31

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY4

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY4
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_32_0_15 : part kit data 2 2 1 [66, 144] (win p22_32 0 15) 40530420240615547614823962836459322879 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_32_15_18 : part kit data 2 2 1 [66, 144] (win p22_32 15 3) 23277748850061499230880328761005310464 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_32Join_0_18 : part kit data 2 2 1 [66, 144] (win p22_32 0 18) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=15) (m:=3) block2221_32_0_15 block2221_32_15_18 (by decide +kernel)
theorem head2221_32 : [[66, 144]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_32) (n:=18) (by decide +kernel) block2221_32Join_0_18) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_32Unit : (win reps2 32 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 32 1 = [[66, 144]] by decide +kernel]
  exact head2221_32
theorem block2221_33_0_15 : part kit data 2 2 1 [66, 260] (win p22_33 0 15) 42535295865117307932921808336783933407 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_33_15_17 : part kit data 2 2 1 [66, 260] (win p22_33 15 2) 664634293011501386062193750556279201 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_33Join_0_17 : part kit data 2 2 1 [66, 260] (win p22_33 0 17) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=15) (m:=2) block2221_33_0_15 block2221_33_15_17 (by decide +kernel)
theorem head2221_33 : [[66, 260]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_33) (n:=17) (by decide +kernel) block2221_33Join_0_17) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_33Unit : (win reps2 33 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 33 1 = [[66, 260]] by decide +kernel]
  exact head2221_33
theorem block2221_34_0_16 : part kit data 2 2 1 [68, 136] (win p22_34 0 16) 42532699716688040519107560679663468543 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_34_16_18 : part kit data 2 2 1 [68, 136] (win p22_34 16 2) 2839558389798966217171929840746528 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_34Join_0_18 : part kit data 2 2 1 [68, 136] (win p22_34 0 18) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=16) (m:=2) block2221_34_0_16 block2221_34_16_18 (by decide +kernel)
theorem head2221_34 : [[68, 136]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_34) (n:=18) (by decide +kernel) block2221_34Join_0_18) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_34Unit : (win reps2 34 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 34 1 = [[68, 136]] by decide +kernel]
  exact head2221_34
theorem block2221_35_0_14 : part kit data 2 2 1 [68, 144] (win p22_35 0 14) 42532699032107198793678758731117396991 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_35_14_20 : part kit data 2 2 1 [68, 144] (win p22_35 14 6) 27252260558484778320831270139424898050 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_35Join_0_20 : part kit data 2 2 1 [68, 144] (win p22_35 0 20) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=14) (m:=6) block2221_35_0_14 block2221_35_14_20 (by decide +kernel)
theorem head2221_35 : [[68, 144]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_35) (n:=20) (by decide +kernel) block2221_35Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_35Unit : (win reps2 35 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 35 1 = [[68, 144]] by decide +kernel]
  exact head2221_35
theorem block2221_36_0_15 : part kit data 2 2 1 [68, 264] (win p22_36 0 15) 42535295825501413285907313657389252479 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_36_15_18 : part kit data 2 2 1 [68, 264] (win p22_36 15 3) 21289350170262484233844759078898121351 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_36Join_0_18 : part kit data 2 2 1 [68, 264] (win p22_36 0 18) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=15) (m:=3) block2221_36_0_15 block2221_36_15_18 (by decide +kernel)
theorem head2221_36 : [[68, 264]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_36) (n:=18) (by decide +kernel) block2221_36Join_0_18) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_36Unit : (win reps2 36 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 36 1 = [[68, 264]] by decide +kernel]
  exact head2221_36
theorem block2221_37_0_15 : part kit data 2 2 1 [80, 260] (win p22_37 0 15) 42532694641133879393708166184534278103 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_37_15_19 : part kit data 2 2 1 [80, 260] (win p22_37 15 4) 511449049750770357736970471111393576 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_37Join_0_19 : part kit data 2 2 1 [80, 260] (win p22_37 0 19) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=15) (m:=4) block2221_37_0_15 block2221_37_15_19 (by decide +kernel)
theorem head2221_37 : [[80, 260]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_37) (n:=19) (by decide +kernel) block2221_37Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_37Unit : (win reps2 37 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 37 1 = [[80, 260]] by decide +kernel]
  exact head2221_37

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY4

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY4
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
theorem book2221Join_7_9 : (win reps2 7 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=7) (n:=1) (m:=1) head2221_7Unit head2221_8Unit
theorem book2221Join_6_9 : (win reps2 6 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=6) (n:=1) (m:=2) head2221_6Unit book2221Join_7_9
theorem book2221Join_4_9 : (win reps2 4 5).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=4) (n:=2) (m:=3) book2221Join_4_6 book2221Join_6_9
theorem book2221Join_0_9 : (win reps2 0 9).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=4) (m:=5) book2221Join_0_4 book2221Join_4_9
theorem book2221Join_9_11 : (win reps2 9 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=9) (n:=1) (m:=1) head2221_9Unit head2221_10Unit
theorem book2221Join_12_14 : (win reps2 12 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=12) (n:=1) (m:=1) head2221_12Unit head2221_13Unit
theorem book2221Join_11_14 : (win reps2 11 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=11) (n:=1) (m:=2) head2221_11Unit book2221Join_12_14
theorem book2221Join_9_14 : (win reps2 9 5).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=9) (n:=2) (m:=3) book2221Join_9_11 book2221Join_11_14
theorem book2221Join_14_16 : (win reps2 14 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=14) (n:=1) (m:=1) head2221_14Unit head2221_15Unit
theorem book2221Join_17_19 : (win reps2 17 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=17) (n:=1) (m:=1) head2221_17Unit head2221_18Unit
theorem book2221Join_16_19 : (win reps2 16 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=16) (n:=1) (m:=2) head2221_16Unit book2221Join_17_19
theorem book2221Join_14_19 : (win reps2 14 5).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=14) (n:=2) (m:=3) book2221Join_14_16 book2221Join_16_19
theorem book2221Join_9_19 : (win reps2 9 10).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=9) (n:=5) (m:=5) book2221Join_9_14 book2221Join_14_19
theorem book2221Join_0_19 : (win reps2 0 19).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=9) (m:=10) book2221Join_0_9 book2221Join_9_19
theorem book2221Join_19_21 : (win reps2 19 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=19) (n:=1) (m:=1) head2221_19Unit head2221_20Unit
theorem book2221Join_21_23 : (win reps2 21 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=21) (n:=1) (m:=1) head2221_21Unit head2221_22Unit
theorem book2221Join_19_23 : (win reps2 19 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=19) (n:=2) (m:=2) book2221Join_19_21 book2221Join_21_23
theorem book2221Join_23_25 : (win reps2 23 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=23) (n:=1) (m:=1) head2221_23Unit head2221_24Unit
theorem book2221Join_26_28 : (win reps2 26 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=26) (n:=1) (m:=1) head2221_26Unit head2221_27Unit
theorem book2221Join_25_28 : (win reps2 25 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=25) (n:=1) (m:=2) head2221_25Unit book2221Join_26_28
theorem book2221Join_23_28 : (win reps2 23 5).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=23) (n:=2) (m:=3) book2221Join_23_25 book2221Join_25_28
theorem book2221Join_19_28 : (win reps2 19 9).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=19) (n:=4) (m:=5) book2221Join_19_23 book2221Join_23_28
theorem book2221Join_28_30 : (win reps2 28 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=28) (n:=1) (m:=1) head2221_28Unit head2221_29Unit
theorem book2221Join_31_33 : (win reps2 31 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=31) (n:=1) (m:=1) head2221_31Unit head2221_32Unit
theorem book2221Join_30_33 : (win reps2 30 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=30) (n:=1) (m:=2) head2221_30Unit book2221Join_31_33
theorem book2221Join_28_33 : (win reps2 28 5).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=28) (n:=2) (m:=3) book2221Join_28_30 book2221Join_30_33
theorem book2221Join_33_35 : (win reps2 33 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=33) (n:=1) (m:=1) head2221_33Unit head2221_34Unit
theorem book2221Join_36_38 : (win reps2 36 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=36) (n:=1) (m:=1) head2221_36Unit head2221_37Unit
theorem book2221Join_35_38 : (win reps2 35 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=35) (n:=1) (m:=2) head2221_35Unit book2221Join_36_38
theorem book2221Join_33_38 : (win reps2 33 5).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=33) (n:=2) (m:=3) book2221Join_33_35 book2221Join_35_38
theorem book2221Join_28_38 : (win reps2 28 10).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=28) (n:=5) (m:=5) book2221Join_28_33 book2221Join_33_38
theorem book2221Join_19_38 : (win reps2 19 19).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=19) (n:=9) (m:=10) book2221Join_19_28 book2221Join_28_38
theorem book2221Join_0_38 : (win reps2 0 38).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=19) (m:=19) book2221Join_0_19 book2221Join_19_38
theorem book2221 : (kit.heads 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  endAll (xs:=reps2) (n:=38) (by decide +kernel) book2221Join_0_38

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY4

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY4
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem allBook : Book kit data bundle :=
  dispatch kit data bundle book4300 book4210 book4111 book3310 book3220 book3211 book2221
theorem allPending : kit.Pending bundle := pending kit data bundle allFacts allBook

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY4

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY4
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem cellInput : OddFive.Cells.CellsOK kit := OddFive.Cells.Y4.asCells (K:=kit) (by decide +kernel)

theorem assembled : ∃ K : Slim.Kit roots, OddFive.Cells.CellsOK K ∧ K.Checked := by
  refine ⟨kit,cellInput,?_⟩
  intro a b c d hs q hq
  exact ⟨kit.lookup bundle a b q, allPending a b c d hs q hq⟩

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY4
