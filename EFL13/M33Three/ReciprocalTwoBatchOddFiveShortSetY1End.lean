module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY1G3
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY1G17
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY1G18
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY1G19
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY1G6
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY1G9
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY1G12
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY1G15
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePalette
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCellsY1End
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY1
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_30_0_15 : part kit data 2 2 1 [65, 258] (win p22_30 0 15) 489134969734482304676480790161638027231 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_30_15_23 : part kit data 2 2 1 [65, 258] (win p22_30 15 8) 202314119643287738696719273016567601967 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_30Join_0_23 : part kit data 2 2 1 [65, 258] (win p22_30 0 23) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=15) (m:=8) block2221_30_0_15 block2221_30_15_23 (by decide +kernel)
theorem head2221_30 : [[65, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_30) (n:=23) (by decide +kernel) block2221_30Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_30Unit : (win reps2 30 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 30 1 = [[65, 258]] by decide +kernel]
  exact head2221_30
theorem block2221_31_0_16 : part kit data 2 2 1 [65, 260] (win p22_31 0 16) 659295625338142171065560756534766436223 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_31_16_23 : part kit data 2 2 1 [65, 260] (win p22_31 16 7) 379080820546652806373418402971144855496 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_31Join_0_23 : part kit data 2 2 1 [65, 260] (win p22_31 0 23) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=16) (m:=7) block2221_31_0_16 block2221_31_16_23 (by decide +kernel)
theorem head2221_31 : [[65, 260]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_31) (n:=23) (by decide +kernel) block2221_31Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_31Unit : (win reps2 31 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 31 1 = [[65, 260]] by decide +kernel]
  exact head2221_31
theorem block2221_32_0_15 : part kit data 2 2 1 [65, 264] (win p22_32 0 15) 489135133182184320075866882007474600959 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_32_15_21 : part kit data 2 2 1 [65, 264] (win p22_32 15 6) 631031602419560896885570009164811573089 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_32Join_0_21 : part kit data 2 2 1 [65, 264] (win p22_32 0 21) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=15) (m:=6) block2221_32_0_15 block2221_32_15_21 (by decide +kernel)
theorem head2221_32 : [[65, 264]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_32) (n:=21) (by decide +kernel) block2221_32Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_32Unit : (win reps2 32 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 32 1 = [[65, 264]] by decide +kernel]
  exact head2221_32
theorem block2221_33_0_14 : part kit data 2 2 1 [72, 144] (win p22_33 0 14) 658632469255402026509889038324638679038 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_33_14_26 : part kit data 2 2 1 [72, 144] (win p22_33 14 12) 326349796615202721332052643469241820159 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_33Join_0_26 : part kit data 2 2 1 [72, 144] (win p22_33 0 26) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=14) (m:=12) block2221_33_0_14 block2221_33_14_26 (by decide +kernel)
theorem head2221_33 : [[72, 144]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_33) (n:=26) (by decide +kernel) block2221_33Join_0_26) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_33Unit : (win reps2 33 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 33 1 = [[72, 144]] by decide +kernel]
  exact head2221_33
theorem block2221_34_0_15 : part kit data 2 2 1 [72, 257] (win p22_34 0 15) 574057906681518984255518016637432217583 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_34_15_21 : part kit data 2 2 1 [72, 257] (win p22_34 15 6) 155083403364599103326148121182150681403 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_34Join_0_21 : part kit data 2 2 1 [72, 257] (win p22_34 0 21) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=15) (m:=6) block2221_34_0_15 block2221_34_15_21 (by decide +kernel)
theorem head2221_34 : [[72, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_34) (n:=21) (by decide +kernel) block2221_34Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_34Unit : (win reps2 34 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 34 1 = [[72, 257]] by decide +kernel]
  exact head2221_34

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY1

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY1
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_35_0_13 : part kit data 2 2 1 [72, 260] (win p22_35 0 13) 659185775803372281293551197605425303545 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_35_13_26 : part kit data 2 2 1 [72, 260] (win p22_35 13 13) 607734973344435197463755002974417921346 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_35_26_33 : part kit data 2 2 1 [72, 260] (win p22_35 26 7) 22765920973498603680714038142268888334 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_35Join_13_33 : part kit data 2 2 1 [72, 260] (win p22_35 13 20) 629005217440278574749908628607926236494 = true :=
  splitPart (i:=13) (n:=13) (m:=7) block2221_35_13_26 block2221_35_26_33 (by decide +kernel)
theorem block2221_35Join_0_33 : part kit data 2 2 1 [72, 260] (win p22_35 0 33) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=13) (m:=20) block2221_35_0_13 block2221_35Join_13_33 (by decide +kernel)
theorem head2221_35 : [[72, 260]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_35) (n:=33) (by decide +kernel) block2221_35Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_35Unit : (win reps2 35 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 35 1 = [[72, 260]] by decide +kernel]
  exact head2221_35
theorem block2221_36_0_15 : part kit data 2 2 1 [96, 144] (win p22_36 0 15) 679733804085234515737370353478565613567 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_36_15_21 : part kit data 2 2 1 [96, 144] (win p22_36 15 6) 298928603521065382906878070075538291994 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_36Join_0_21 : part kit data 2 2 1 [96, 144] (win p22_36 0 21) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=15) (m:=6) block2221_36_0_15 block2221_36_15_21 (by decide +kernel)
theorem head2221_36 : [[96, 144]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_36) (n:=21) (by decide +kernel) block2221_36Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_36Unit : (win reps2 36 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 36 1 = [[96, 144]] by decide +kernel]
  exact head2221_36
theorem block2221_37_0_15 : part kit data 2 2 1 [96, 257] (win p22_37 0 15) 510402613864094311591166212398548778971 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_37_15_20 : part kit data 2 2 1 [96, 257] (win p22_37 15 5) 175484873319647253595716772755167772725 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_37Join_0_20 : part kit data 2 2 1 [96, 257] (win p22_37 0 20) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=15) (m:=5) block2221_37_0_15 block2221_37_15_20 (by decide +kernel)
theorem head2221_37 : [[96, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_37) (n:=20) (by decide +kernel) block2221_37Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_37Unit : (win reps2 37 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 37 1 = [[96, 257]] by decide +kernel]
  exact head2221_37
theorem block2221_38_0_14 : part kit data 2 2 1 [96, 260] (win p22_38 0 14) 478438636568655526817537088608551271390 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_38_14_25 : part kit data 2 2 1 [96, 260] (win p22_38 14 11) 293205576611156520039346017390372711529 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_38Join_0_25 : part kit data 2 2 1 [96, 260] (win p22_38 0 25) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=14) (m:=11) block2221_38_0_14 block2221_38_14_25 (by decide +kernel)
theorem head2221_38 : [[96, 260]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_38) (n:=25) (by decide +kernel) block2221_38Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_38Unit : (win reps2 38 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 38 1 = [[96, 260]] by decide +kernel]
  exact head2221_38
theorem block2221_39_0_14 : part kit data 2 2 1 [96, 264] (win p22_39 0 14) 656638624688684726664640255192973962239 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_39_14_21 : part kit data 2 2 1 [96, 264] (win p22_39 14 7) 68036673577878739222851357345534721798 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_39Join_0_21 : part kit data 2 2 1 [96, 264] (win p22_39 0 21) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=14) (m:=7) block2221_39_0_14 block2221_39_14_21 (by decide +kernel)
theorem head2221_39 : [[96, 264]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_39) (n:=21) (by decide +kernel) block2221_39Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_39Unit : (win reps2 39 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 39 1 = [[96, 264]] by decide +kernel]
  exact head2221_39

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY1

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY1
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
theorem book2221Join_5_7 : (win reps2 5 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=5) (n:=1) (m:=1) head2221_5Unit head2221_6Unit
theorem book2221Join_8_10 : (win reps2 8 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=8) (n:=1) (m:=1) head2221_8Unit head2221_9Unit
theorem book2221Join_7_10 : (win reps2 7 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=7) (n:=1) (m:=2) head2221_7Unit book2221Join_8_10
theorem book2221Join_5_10 : (win reps2 5 5).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=5) (n:=2) (m:=3) book2221Join_5_7 book2221Join_7_10
theorem book2221Join_0_10 : (win reps2 0 10).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=5) (m:=5) book2221Join_0_5 book2221Join_5_10
theorem book2221Join_10_12 : (win reps2 10 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=10) (n:=1) (m:=1) head2221_10Unit head2221_11Unit
theorem book2221Join_13_15 : (win reps2 13 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=13) (n:=1) (m:=1) head2221_13Unit head2221_14Unit
theorem book2221Join_12_15 : (win reps2 12 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=12) (n:=1) (m:=2) head2221_12Unit book2221Join_13_15
theorem book2221Join_10_15 : (win reps2 10 5).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=10) (n:=2) (m:=3) book2221Join_10_12 book2221Join_12_15
theorem book2221Join_15_17 : (win reps2 15 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=15) (n:=1) (m:=1) head2221_15Unit head2221_16Unit
theorem book2221Join_18_20 : (win reps2 18 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=18) (n:=1) (m:=1) head2221_18Unit head2221_19Unit
theorem book2221Join_17_20 : (win reps2 17 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=17) (n:=1) (m:=2) head2221_17Unit book2221Join_18_20
theorem book2221Join_15_20 : (win reps2 15 5).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=15) (n:=2) (m:=3) book2221Join_15_17 book2221Join_17_20
theorem book2221Join_10_20 : (win reps2 10 10).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=10) (n:=5) (m:=5) book2221Join_10_15 book2221Join_15_20
theorem book2221Join_0_20 : (win reps2 0 20).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=10) (m:=10) book2221Join_0_10 book2221Join_10_20
theorem book2221Join_20_22 : (win reps2 20 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=20) (n:=1) (m:=1) head2221_20Unit head2221_21Unit
theorem book2221Join_23_25 : (win reps2 23 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=23) (n:=1) (m:=1) head2221_23Unit head2221_24Unit
theorem book2221Join_22_25 : (win reps2 22 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=22) (n:=1) (m:=2) head2221_22Unit book2221Join_23_25
theorem book2221Join_20_25 : (win reps2 20 5).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=20) (n:=2) (m:=3) book2221Join_20_22 book2221Join_22_25
theorem book2221Join_25_27 : (win reps2 25 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=25) (n:=1) (m:=1) head2221_25Unit head2221_26Unit
theorem book2221Join_28_30 : (win reps2 28 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=28) (n:=1) (m:=1) head2221_28Unit head2221_29Unit
theorem book2221Join_27_30 : (win reps2 27 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=27) (n:=1) (m:=2) head2221_27Unit book2221Join_28_30
theorem book2221Join_25_30 : (win reps2 25 5).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=25) (n:=2) (m:=3) book2221Join_25_27 book2221Join_27_30
theorem book2221Join_20_30 : (win reps2 20 10).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=20) (n:=5) (m:=5) book2221Join_20_25 book2221Join_25_30
theorem book2221Join_30_32 : (win reps2 30 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=30) (n:=1) (m:=1) head2221_30Unit head2221_31Unit
theorem book2221Join_33_35 : (win reps2 33 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=33) (n:=1) (m:=1) head2221_33Unit head2221_34Unit
theorem book2221Join_32_35 : (win reps2 32 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=32) (n:=1) (m:=2) head2221_32Unit book2221Join_33_35
theorem book2221Join_30_35 : (win reps2 30 5).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=30) (n:=2) (m:=3) book2221Join_30_32 book2221Join_32_35
theorem book2221Join_35_37 : (win reps2 35 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=35) (n:=1) (m:=1) head2221_35Unit head2221_36Unit
theorem book2221Join_38_40 : (win reps2 38 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=38) (n:=1) (m:=1) head2221_38Unit head2221_39Unit
theorem book2221Join_37_40 : (win reps2 37 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=37) (n:=1) (m:=2) head2221_37Unit book2221Join_38_40
theorem book2221Join_35_40 : (win reps2 35 5).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=35) (n:=2) (m:=3) book2221Join_35_37 book2221Join_37_40
theorem book2221Join_30_40 : (win reps2 30 10).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=30) (n:=5) (m:=5) book2221Join_30_35 book2221Join_35_40
theorem book2221Join_20_40 : (win reps2 20 20).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=20) (n:=10) (m:=10) book2221Join_20_30 book2221Join_30_40
theorem book2221Join_0_40 : (win reps2 0 40).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=20) (m:=20) book2221Join_0_20 book2221Join_20_40
theorem book2221 : (kit.heads 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  endAll (xs:=reps2) (n:=40) (by decide +kernel) book2221Join_0_40

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY1

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY1
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem allBook : Book kit data bundle :=
  dispatch kit data bundle book4300 book4210 book4111 book3310 book3220 book3211 book2221
theorem allPending : kit.Pending bundle := pending kit data bundle allFacts allBook

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY1

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY1
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem cellInput : OddFive.Cells.CellsOK kit := OddFive.Cells.Y1.asCells (K:=kit) (by decide +kernel)

theorem assembled : ∃ K : Slim.Kit roots, OddFive.Cells.CellsOK K ∧ K.Checked := by
  refine ⟨kit,cellInput,?_⟩
  intro a b c d hs q hq
  exact ⟨kit.lookup bundle a b q, allPending a b c d hs q hq⟩

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY1
