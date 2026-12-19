module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY12G0
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY12G2
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY12G6
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY12
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_8_0_15 : part kit data 2 2 1 [9, 66] (win p22_8 0 15) 5192296829520607957779327416692319 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_8_15_20 : part kit data 2 2 1 [9, 66] (win p22_8 15 5) 5882046206310164528211982756191158 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_8Join_0_20 : part kit data 2 2 1 [9, 66] (win p22_8 0 20) 10384593717069655257060992658440191 = true :=
  splitPart (i:=0) (n:=15) (m:=5) block2221_8_0_15 block2221_8_15_20 (by decide +kernel)
theorem head2221_8 : [[9, 66]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_8) (n:=20) (by decide +kernel) block2221_8Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_8Unit : (win reps2 8 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 8 1 = [[9, 66]] by decide +kernel]
  exact head2221_8
theorem block2221_9_0_15 : part kit data 2 2 1 [9, 68] (win p22_9 0 15) 10382692241169312912958747603631999 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_9_15_17 : part kit data 2 2 1 [9, 68] (win p22_9 15 2) 113871160153398998023731558484643 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_9Join_0_17 : part kit data 2 2 1 [9, 68] (win p22_9 0 17) 10384593717069655257060992658440191 = true :=
  splitPart (i:=0) (n:=15) (m:=2) block2221_9_0_15 block2221_9_15_17 (by decide +kernel)
theorem head2221_9 : [[9, 68]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_9) (n:=17) (by decide +kernel) block2221_9Join_0_17) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_9Unit : (win reps2 9 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 9 1 = [[9, 68]] by decide +kernel]
  exact head2221_9
theorem block2221_10_0_15 : part kit data 2 2 1 [9, 130] (win p22_10 0 15) 10378255463690724791423936434723711 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_10_15_19 : part kit data 2 2 1 [9, 130] (win p22_10 15 4) 7572270395839157338324972320423815 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_10Join_0_19 : part kit data 2 2 1 [9, 130] (win p22_10 0 19) 10384593717069655257060992658440191 = true :=
  splitPart (i:=0) (n:=15) (m:=4) block2221_10_0_15 block2221_10_15_19 (by decide +kernel)
theorem head2221_10 : [[9, 130]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_10) (n:=19) (by decide +kernel) block2221_10Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_10Unit : (win reps2 10 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 10 1 = [[9, 130]] by decide +kernel]
  exact head2221_10
theorem block2221_11_0_14 : part kit data 2 2 1 [12, 48] (win p22_11 0 14) 10384593717069655257060992658440191 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_11 : [[12, 48]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_11) (n:=14) (by decide +kernel) block2221_11_0_14) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_11Unit : (win reps2 11 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 11 1 = [[12, 48]] by decide +kernel]
  exact head2221_11
theorem block2221_12_0_15 : part kit data 2 2 1 [12, 129] (win p22_12 0 15) 10382692241169312912958197845458943 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_12_15_17 : part kit data 2 2 1 [12, 129] (win p22_12 15 2) 8034233504945223453849772972965908 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_12Join_0_17 : part kit data 2 2 1 [12, 129] (win p22_12 0 17) 10384593717069655257060992658440191 = true :=
  splitPart (i:=0) (n:=15) (m:=2) block2221_12_0_15 block2221_12_15_17 (by decide +kernel)
theorem head2221_12 : [[12, 129]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_12) (n:=17) (by decide +kernel) block2221_12Join_0_17) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_12Unit : (win reps2 12 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 12 1 = [[12, 129]] by decide +kernel]
  exact head2221_12
theorem block2221_13_0_15 : part kit data 2 2 1 [48, 72] (win p22_13 0 15) 10384593717069655257060992658440191 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_13 : [[48, 72]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_13) (n:=15) (by decide +kernel) block2221_13_0_15) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_13Unit : (win reps2 13 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 13 1 = [[48, 72]] by decide +kernel]
  exact head2221_13
theorem block2221_14_0_15 : part kit data 2 2 1 [48, 129] (win p22_14 0 15) 10384593717069655257060975478538111 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_14_15_17 : part kit data 2 2 1 [48, 129] (win p22_14 15 2) 195287865249754290887997106323598 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_14Join_0_17 : part kit data 2 2 1 [48, 129] (win p22_14 0 17) 10384593717069655257060992658440191 = true :=
  splitPart (i:=0) (n:=15) (m:=2) block2221_14_0_15 block2221_14_15_17 (by decide +kernel)
theorem head2221_14 : [[48, 129]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_14) (n:=17) (by decide +kernel) block2221_14Join_0_17) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_14Unit : (win reps2 14 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 14 1 = [[48, 129]] by decide +kernel]
  exact head2221_14
theorem block2221_15_0_14 : part kit data 2 2 1 [129, 258] (win p22_15 0 14) 10378889289368480648549868003635135 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_15_14_18 : part kit data 2 2 1 [129, 258] (win p22_15 14 4) 3981476627991938266066411821390455 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_15Join_0_18 : part kit data 2 2 1 [129, 258] (win p22_15 0 18) 10384593717069655257060992658440191 = true :=
  splitPart (i:=0) (n:=14) (m:=4) block2221_15_0_14 block2221_15_14_18 (by decide +kernel)
theorem head2221_15 : [[129, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_15) (n:=18) (by decide +kernel) block2221_15Join_0_18) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_15Unit : (win reps2 15 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 15 1 = [[129, 258]] by decide +kernel]
  exact head2221_15

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY12

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY12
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
theorem book2221 : (kit.heads 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  endAll (xs:=reps2) (n:=16) (by decide +kernel) book2221Join_0_16

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY12
