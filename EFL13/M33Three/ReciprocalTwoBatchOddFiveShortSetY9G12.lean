module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY9G0
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY9G2
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY9G10
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY9G11
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY9
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_16_0_16 : part kit data 2 2 1 [17, 264] (win p22_16 0 16) 42535295860063393396448916074368335871 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_16_16_19 : part kit data 2 2 1 [17, 264] (win p22_16 16 3) 21934858086603658731380638195914899720 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_16Join_0_19 : part kit data 2 2 1 [17, 264] (win p22_16 0 19) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=16) (m:=3) block2221_16_0_16 block2221_16_16_19 (by decide +kernel)
theorem head2221_16 : [[17, 264]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_16) (n:=19) (by decide +kernel) block2221_16Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_16Unit : (win reps2 16 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 16 1 = [[17, 264]] by decide +kernel]
  exact head2221_16
theorem block2221_17_0_14 : part kit data 2 2 1 [20, 40] (win p22_17 0 14) 39211819909916213560274017222841592830 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_17_14_23 : part kit data 2 2 1 [20, 40] (win p22_17 14 9) 40799603729486706574541764551952381261 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_17Join_0_23 : part kit data 2 2 1 [20, 40] (win p22_17 0 23) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=14) (m:=9) block2221_17_0_14 block2221_17_14_23 (by decide +kernel)
theorem head2221_17 : [[20, 40]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_17) (n:=23) (by decide +kernel) block2221_17Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_17Unit : (win reps2 17 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 17 1 = [[20, 40]] by decide +kernel]
  exact head2221_17
theorem block2221_18_0_15 : part kit data 2 2 1 [20, 72] (win p22_18 0 15) 42535131054435706322748890904126291967 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_18_15_19 : part kit data 2 2 1 [20, 72] (win p22_18 15 4) 37223467338848997473690039816294506496 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_18Join_0_19 : part kit data 2 2 1 [20, 72] (win p22_18 0 19) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=15) (m:=4) block2221_18_0_15 block2221_18_15_19 (by decide +kernel)
theorem head2221_18 : [[20, 72]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_18) (n:=19) (by decide +kernel) block2221_18Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_18Unit : (win reps2 18 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 18 1 = [[20, 72]] by decide +kernel]
  exact head2221_18
theorem block2221_19_0_16 : part kit data 2 2 1 [20, 192] (win p22_19 0 16) 42532373919264874700263891370317316087 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_19_16_21 : part kit data 2 2 1 [20, 192] (win p22_19 16 5) 32736591730261542043762353451672158216 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_19Join_0_21 : part kit data 2 2 1 [20, 192] (win p22_19 0 21) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=16) (m:=5) block2221_19_0_16 block2221_19_16_21 (by decide +kernel)
theorem head2221_19 : [[20, 192]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_19) (n:=21) (by decide +kernel) block2221_19Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_19Unit : (win reps2 19 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 19 1 = [[20, 192]] by decide +kernel]
  exact head2221_19
theorem block2221_20_0_15 : part kit data 2 2 1 [20, 264] (win p22_20 0 15) 39542990132639943463128004993678835711 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_20_15_22 : part kit data 2 2 1 [20, 264] (win p22_20 15 7) 31189145368881556797524721002150365529 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_20Join_0_22 : part kit data 2 2 1 [20, 264] (win p22_20 0 22) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=15) (m:=7) block2221_20_0_15 block2221_20_15_22 (by decide +kernel)
theorem head2221_20 : [[20, 264]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_20) (n:=22) (by decide +kernel) block2221_20Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_20Unit : (win reps2 20 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 20 1 = [[20, 264]] by decide +kernel]
  exact head2221_20
theorem block2221_21_0_16 : part kit data 2 2 1 [48, 192] (win p22_21 0 16) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_21 : [[48, 192]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_21) (n:=16) (by decide +kernel) block2221_21_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_21Unit : (win reps2 21 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 21 1 = [[48, 192]] by decide +kernel]
  exact head2221_21
theorem block2221_22_0_16 : part kit data 2 2 1 [48, 260] (win p22_22 0 16) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_22 : [[48, 260]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_22) (n:=16) (by decide +kernel) block2221_22_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_22Unit : (win reps2 22 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 22 1 = [[48, 260]] by decide +kernel]
  exact head2221_22

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY9

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY9
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book2221Join_0_2 : (win reps2 0 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=1) (m:=1) head2221_0Unit head2221_1Unit
theorem book2221Join_3_5 : (win reps2 3 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=3) (n:=1) (m:=1) head2221_3Unit head2221_4Unit
theorem book2221Join_2_5 : (win reps2 2 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=2) (n:=1) (m:=2) head2221_2Unit book2221Join_3_5
theorem book2221Join_0_5 : (win reps2 0 5).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=2) (m:=3) book2221Join_0_2 book2221Join_2_5
theorem book2221Join_6_8 : (win reps2 6 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=6) (n:=1) (m:=1) head2221_6Unit head2221_7Unit
theorem book2221Join_5_8 : (win reps2 5 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=5) (n:=1) (m:=2) head2221_5Unit book2221Join_6_8
theorem book2221Join_9_11 : (win reps2 9 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=9) (n:=1) (m:=1) head2221_9Unit head2221_10Unit
theorem book2221Join_8_11 : (win reps2 8 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=8) (n:=1) (m:=2) head2221_8Unit book2221Join_9_11
theorem book2221Join_5_11 : (win reps2 5 6).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=5) (n:=3) (m:=3) book2221Join_5_8 book2221Join_8_11
theorem book2221Join_0_11 : (win reps2 0 11).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=5) (m:=6) book2221Join_0_5 book2221Join_5_11
theorem book2221Join_12_14 : (win reps2 12 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=12) (n:=1) (m:=1) head2221_12Unit head2221_13Unit
theorem book2221Join_11_14 : (win reps2 11 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=11) (n:=1) (m:=2) head2221_11Unit book2221Join_12_14
theorem book2221Join_15_17 : (win reps2 15 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=15) (n:=1) (m:=1) head2221_15Unit head2221_16Unit
theorem book2221Join_14_17 : (win reps2 14 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=14) (n:=1) (m:=2) head2221_14Unit book2221Join_15_17
theorem book2221Join_11_17 : (win reps2 11 6).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=11) (n:=3) (m:=3) book2221Join_11_14 book2221Join_14_17
theorem book2221Join_18_20 : (win reps2 18 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=18) (n:=1) (m:=1) head2221_18Unit head2221_19Unit
theorem book2221Join_17_20 : (win reps2 17 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=17) (n:=1) (m:=2) head2221_17Unit book2221Join_18_20
theorem book2221Join_21_23 : (win reps2 21 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=21) (n:=1) (m:=1) head2221_21Unit head2221_22Unit
theorem book2221Join_20_23 : (win reps2 20 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=20) (n:=1) (m:=2) head2221_20Unit book2221Join_21_23
theorem book2221Join_17_23 : (win reps2 17 6).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=17) (n:=3) (m:=3) book2221Join_17_20 book2221Join_20_23
theorem book2221Join_11_23 : (win reps2 11 12).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=11) (n:=6) (m:=6) book2221Join_11_17 book2221Join_17_23
theorem book2221Join_0_23 : (win reps2 0 23).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=11) (m:=12) book2221Join_0_11 book2221Join_11_23
theorem book2221 : (kit.heads 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  endAll (xs:=reps2) (n:=23) (by decide +kernel) book2221Join_0_23

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY9
