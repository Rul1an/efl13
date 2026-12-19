module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY6G2
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY6G10
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY6G16
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY6G18
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY6G12
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY6End
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_15_0_11 : part kit data 2 2 1 [12, 257] (win p22_15 0 11) 5888120912337707408235693394482618876465910833152 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_15_11_23 : part kit data 2 2 1 [12, 257] (win p22_15 11 12) 17343998185212106029044955889321147552685703110655 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_15_23_25 : part kit data 2 2 1 [12, 257] (win p22_15 23 2) 551542030260697251984661441639120733942159835136 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_15Join_11_25 : part kit data 2 2 1 [12, 257] (win p22_15 11 14) 17530164806129443727512416795795372931477527404543 = true :=
  splitPart (i:=11) (n:=12) (m:=2) block2221_15_11_23 block2221_15_23_25 (by decide +kernel)
theorem block2221_15Join_0_25 : part kit data 2 2 1 [12, 257] (win p22_15 0 25) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=11) (m:=14) block2221_15_0_11 block2221_15Join_11_25 (by decide +kernel)
theorem head2221_15 : [[12, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_15) (n:=25) (by decide +kernel) block2221_15Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_15Unit : (win reps2 15 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 15 1 = [[12, 257]] by decide +kernel]
  exact head2221_15
theorem block2221_16_0_10 : part kit data 2 2 1 [24, 96] (win p22_16 0 10) 4627820659810496219263035835321019097144627074812 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_16_10_21 : part kit data 2 2 1 [24, 96] (win p22_16 10 11) 6982839320224880228712318224645972417084113714087 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_16_21_25 : part kit data 2 2 1 [24, 96] (win p22_16 21 4) 12173173977183644189845753523346047089928471412740 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_16Join_10_25 : part kit data 2 2 1 [24, 96] (win p22_16 10 15) 18767801924987186397356901571291638173973586639783 = true :=
  splitPart (i:=10) (n:=11) (m:=4) block2221_16_10_21 block2221_16_21_25 (by decide +kernel)
theorem block2221_16Join_0_25 : part kit data 2 2 1 [24, 96] (win p22_16 0 25) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=10) (m:=15) block2221_16_0_10 block2221_16Join_10_25 (by decide +kernel)
theorem head2221_16 : [[24, 96]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_16) (n:=25) (by decide +kernel) block2221_16Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_16Unit : (win reps2 16 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 16 1 = [[24, 96]] by decide +kernel]
  exact head2221_16
theorem block2221_17_0_11 : part kit data 2 2 1 [24, 160] (win p22_17 0 11) 12074852713836265743887233112011877793923806379548 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_17_11_21 : part kit data 2 2 1 [24, 160] (win p22_17 11 10) 11035126719912912947035219933166704477573576581605 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_17_21_25 : part kit data 2 2 1 [24, 160] (win p22_17 21 4) 1735552930800111302026885128229185707519560941830 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_17Join_11_25 : part kit data 2 2 1 [24, 160] (win p22_17 11 14) 11309175051564399647999364067924979250772022321639 = true :=
  splitPart (i:=11) (n:=10) (m:=4) block2221_17_11_21 block2221_17_21_25 (by decide +kernel)
theorem block2221_17Join_0_25 : part kit data 2 2 1 [24, 160] (win p22_17 0 25) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=11) (m:=14) block2221_17_0_11 block2221_17Join_11_25 (by decide +kernel)
theorem head2221_17 : [[24, 160]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_17) (n:=25) (by decide +kernel) block2221_17Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_17Unit : (win reps2 17 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 17 1 = [[24, 160]] by decide +kernel]
  exact head2221_17
theorem block2221_18_0_11 : part kit data 2 2 1 [24, 257] (win p22_18 0 11) 7787538181216936976781024400266583449481997062006 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_18_11_22 : part kit data 2 2 1 [24, 257] (win p22_18 11 11) 3923034712619424362850544647030061827071146307781 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_18_22_25 : part kit data 2 2 1 [24, 257] (win p22_18 22 3) 11719130804811640343631223902198429452969418211336 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_18Join_11_25 : part kit data 2 2 1 [24, 257] (win p22_18 11 14) 15619329554347437024866817860524959017839456809165 = true :=
  splitPart (i:=11) (n:=11) (m:=3) block2221_18_11_22 block2221_18_22_25 (by decide +kernel)
theorem block2221_18Join_0_25 : part kit data 2 2 1 [24, 257] (win p22_18 0 25) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=11) (m:=14) block2221_18_0_11 block2221_18Join_11_25 (by decide +kernel)
theorem head2221_18 : [[24, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_18) (n:=25) (by decide +kernel) block2221_18Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_18Unit : (win reps2 18 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 18 1 = [[24, 257]] by decide +kernel]
  exact head2221_18
theorem block2221_19_0_11 : part kit data 2 2 1 [136, 257] (win p22_19 0 11) 1959732516674320579098947230532447011363993542798 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_19_11_22 : part kit data 2 2 1 [136, 257] (win p22_19 11 11) 4001970298765559060216719281498536942783829778289 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_19_22_25 : part kit data 2 2 1 [136, 257] (win p22_19 22 3) 17812095806531228158283006166723089358126684569600 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_19Join_11_25 : part kit data 2 2 1 [136, 257] (win p22_19 11 14) 21539989946758993652238899649128027433144674819953 = true :=
  splitPart (i:=11) (n:=11) (m:=3) block2221_19_11_22 block2221_19_22_25 (by decide +kernel)
theorem block2221_19Join_0_25 : part kit data 2 2 1 [136, 257] (win p22_19 0 25) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=11) (m:=14) block2221_19_0_11 block2221_19Join_11_25 (by decide +kernel)
theorem head2221_19 : [[136, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_19) (n:=25) (by decide +kernel) block2221_19Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_19Unit : (win reps2 19 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 19 1 = [[136, 257]] by decide +kernel]
  exact head2221_19

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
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
theorem book2221 : (kit.heads 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  endAll (xs:=reps2) (n:=20) (by decide +kernel) book2221Join_0_20

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem allBook : Book kit data bundle :=
  dispatch kit data bundle book4300 book4210 book4111 book3310 book3220 book3211 book2221
theorem allPending : kit.Pending bundle := pending kit data bundle allFacts allBook

end EFL13M33Three.QuadNine.OddFour.Tables.Y6
namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open OddThree.OrbitRows
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem cellInput : OddFour.CellsOK kit := OddFour.Cells.Y6.asCells (K:=kit) (by decide +kernel)
theorem assembled : ∃ K : Slim.Kit roots, OddFour.CellsOK K ∧ K.Checked := by
  refine ⟨kit,cellInput,?_⟩
  intro a b c d hs q hq
  exact ⟨kit.lookup bundle a b q, allPending a b c d hs q hq⟩
end EFL13M33Three.QuadNine.OddFour.Tables.Y6
