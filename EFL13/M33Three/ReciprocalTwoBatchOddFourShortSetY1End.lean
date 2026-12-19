module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY1G12
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY1G32
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY1G20
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY1End
@[expose] public section
set_option Elab.async false

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y1
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_45_0_16 : part kit data 2 1 1 [10, 65, 260] (win p32_45 0 16) 11303433798958700765932854663539237002334285246463 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_45_16_33 : part kit data 2 1 1 [10, 65, 260] (win p32_45 16 17) 9940072098012926317715503947554130357478227535807 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_45_33_35 : part kit data 2 1 1 [10, 65, 260] (win p32_45 33 2) 11692375486947687752518582403406146945754736373760 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_45Join_16_35 : part kit data 2 1 1 [10, 65, 260] (win p32_45 16 19) 21632447584109908152892125808453542193802759468991 = true :=
  splitPart (i:=16) (n:=17) (m:=2) block3211_45_16_33 block3211_45_33_35 (by decide +kernel)
theorem block3211_45Join_0_35 : part kit data 2 1 1 [10, 65, 260] (win p32_45 0 35) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=16) (m:=19) block3211_45_0_16 block3211_45Join_16_35 (by decide +kernel)
theorem head3211_45 : [[10, 65, 260]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_45) (n:=35) (by decide +kernel) block3211_45Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_45Unit : (win reps3 45 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 45 1 = [[10, 65, 260]] by decide +kernel]
  exact head3211_45
theorem block3211_46_0_16 : part kit data 2 1 1 [10, 65, 288] (win p32_46 0 16) 13976821065015643370744202747924383817025843101693 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_46_16_33 : part kit data 2 1 1 [10, 65, 288] (win p32_46 16 17) 21921314270833310163732004294253091304464071679663 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_46_33_37 : part kit data 2 1 1 [10, 65, 288] (win p32_46 33 4) 12881101504372962628804259359032366009943830604501 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_46Join_16_37 : part kit data 2 1 1 [10, 65, 288] (win p32_46 16 21) 21921314396063451946947152796563106885768492809983 = true :=
  splitPart (i:=16) (n:=17) (m:=4) block3211_46_16_33 block3211_46_33_37 (by decide +kernel)
theorem block3211_46Join_0_37 : part kit data 2 1 1 [10, 65, 288] (win p32_46 0 37) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=16) (m:=21) block3211_46_0_16 block3211_46Join_16_37 (by decide +kernel)
theorem head3211_46 : [[10, 65, 288]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_46) (n:=37) (by decide +kernel) block3211_46Join_0_37) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_46Unit : (win reps3 46 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 46 1 = [[10, 65, 288]] by decide +kernel]
  exact head3211_46
theorem block3211_47_0_17 : part kit data 2 1 1 [10, 68, 129] (win p32_47 0 17) 13403015413451870247161644145901166472351898910719 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_47_17_34 : part kit data 2 1 1 [10, 68, 129] (win p32_47 17 17) 11462525075145191380167159446273104183814465716215 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_47Join_0_34 : part kit data 2 1 1 [10, 68, 129] (win p32_47 0 34) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=17) block3211_47_0_17 block3211_47_17_34 (by decide +kernel)
theorem head3211_47 : [[10, 68, 129]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_47) (n:=34) (by decide +kernel) block3211_47Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_47Unit : (win reps3 47 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 47 1 = [[10, 68, 129]] by decide +kernel]
  exact head3211_47
theorem block3211_48_0_18 : part kit data 2 1 1 [10, 68, 257] (win p32_48 0 18) 17617923080935151987468293467572976202312369307615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_48_18_34 : part kit data 2 1 1 [10, 68, 257] (win p32_48 18 16) 11612658650082781013933231538693951730981111070591 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_48Join_0_34 : part kit data 2 1 1 [10, 68, 257] (win p32_48 0 34) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=18) (m:=16) block3211_48_0_18 block3211_48_18_34 (by decide +kernel)
theorem head3211_48 : [[10, 68, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_48) (n:=34) (by decide +kernel) block3211_48Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_48Unit : (win reps3 48 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 48 1 = [[10, 68, 257]] by decide +kernel]
  exact head3211_48
theorem block3211_49_0_16 : part kit data 2 1 1 [10, 68, 288] (win p32_49 0 16) 3102688005785823023749006221541577697495702568701 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_49_16_33 : part kit data 2 1 1 [10, 68, 288] (win p32_49 16 17) 20571430702570587275281099997221519586153029631999 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_49_33_40 : part kit data 2 1 1 [10, 68, 288] (win p32_49 33 7) 20286909448821707878346519633270571314057158655669 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_49Join_16_40 : part kit data 2 1 1 [10, 68, 288] (win p32_49 16 24) 23314603585432283549361441899778889851804470673407 = true :=
  splitPart (i:=16) (n:=17) (m:=7) block3211_49_16_33 block3211_49_33_40 (by decide +kernel)
theorem block3211_49Join_0_40 : part kit data 2 1 1 [10, 68, 288] (win p32_49 0 40) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=16) (m:=24) block3211_49_0_16 block3211_49Join_16_40 (by decide +kernel)
theorem head3211_49 : [[10, 68, 288]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_49) (n:=40) (by decide +kernel) block3211_49Join_0_40) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_49Unit : (win reps3 49 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 49 1 = [[10, 68, 288]] by decide +kernel]
  exact head3211_49

end EFL13M33Three.QuadNine.OddFour.Tables.Y1

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y1
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_50_0_17 : part kit data 2 1 1 [10, 80, 129] (win p32_50 0 17) 10159124184548550137052224752550147545816945917919 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_50_17_33 : part kit data 2 1 1 [10, 80, 129] (win p32_50 17 16) 22000903313653881977593391995494021500141658176379 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_50_33_39 : part kit data 2 1 1 [10, 80, 129] (win p32_50 33 6) 8061767028835217594363588490507682728998502089 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_50Join_17_39 : part kit data 2 1 1 [10, 80, 129] (win p32_50 17 22) 22002352864814058931871931939221076700470777479163 = true :=
  splitPart (i:=17) (n:=16) (m:=6) block3211_50_17_33 block3211_50_33_39 (by decide +kernel)
theorem block3211_50Join_0_39 : part kit data 2 1 1 [10, 80, 129] (win p32_50 0 39) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=22) block3211_50_0_17 block3211_50Join_17_39 (by decide +kernel)
theorem head3211_50 : [[10, 80, 129]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_50) (n:=39) (by decide +kernel) block3211_50Join_0_39) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_50Unit : (win reps3 50 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 50 1 = [[10, 80, 129]] by decide +kernel]
  exact head3211_50
theorem block3211_51_0_19 : part kit data 2 1 1 [10, 80, 132] (win p32_51 0 19) 17526572678114500604395114823978855946064567992319 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_51_19_35 : part kit data 2 1 1 [10, 80, 132] (win p32_51 19 16) 11209513907869981136177744578462379995251331563519 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_51Join_0_35 : part kit data 2 1 1 [10, 80, 132] (win p32_51 0 35) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=19) (m:=16) block3211_51_0_19 block3211_51_19_35 (by decide +kernel)
theorem head3211_51 : [[10, 80, 132]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_51) (n:=35) (by decide +kernel) block3211_51Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_51Unit : (win reps3 51 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 51 1 = [[10, 80, 132]] by decide +kernel]
  exact head3211_51
theorem block3211_52_0_18 : part kit data 2 1 1 [10, 80, 257] (win p32_52 0 18) 20452450802480721494138190977264500226322740543487 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_52_18_36 : part kit data 2 1 1 [10, 80, 257] (win p32_52 18 18) 10468861814936295952722146975667195696434682788444 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_52_36_37 : part kit data 2 1 1 [10, 80, 257] (win p32_52 36 1) 777381676875578992090793603288154767077203257860 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_52Join_18_37 : part kit data 2 1 1 [10, 80, 257] (win p32_52 18 19) 11199612633601747411823989392028795970780764568156 = true :=
  splitPart (i:=18) (n:=18) (m:=1) block3211_52_18_36 block3211_52_36_37 (by decide +kernel)
theorem block3211_52Join_0_37 : part kit data 2 1 1 [10, 80, 257] (win p32_52 0 37) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=18) (m:=19) block3211_52_0_18 block3211_52Join_18_37 (by decide +kernel)
theorem head3211_52 : [[10, 80, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_52) (n:=37) (by decide +kernel) block3211_52Join_0_37) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_52Unit : (win reps3 52 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 52 1 = [[10, 80, 257]] by decide +kernel]
  exact head3211_52
theorem block3211_53_0_18 : part kit data 2 1 1 [10, 80, 260] (win p32_53 0 18) 21100429477725142631013660464381264906993299865599 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_53_18_33 : part kit data 2 1 1 [10, 80, 260] (win p32_53 18 15) 11265167490966118921224185688799638220739539107423 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_53Join_0_33 : part kit data 2 1 1 [10, 80, 260] (win p32_53 0 33) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=18) (m:=15) block3211_53_0_18 block3211_53_18_33 (by decide +kernel)
theorem head3211_53 : [[10, 80, 260]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_53) (n:=33) (by decide +kernel) block3211_53Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_53Unit : (win reps3 53 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 53 1 = [[10, 80, 260]] by decide +kernel]
  exact head3211_53
theorem block3211_54_0_16 : part kit data 2 1 1 [10, 80, 288] (win p32_54 0 16) 2693567589477017924358707217625897226440066186743 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_54_16_33 : part kit data 2 1 1 [10, 80, 288] (win p32_54 16 17) 18562131280808324379137900765849695714542272638719 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_54_33_35 : part kit data 2 1 1 [10, 80, 288] (win p32_54 33 2) 3062605940285172281256464990608822750712881088576 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_54Join_16_35 : part kit data 2 1 1 [10, 80, 288] (win p32_54 16 19) 21531252497221256278043843223633741268459460751103 = true :=
  splitPart (i:=16) (n:=17) (m:=2) block3211_54_16_33 block3211_54_33_35 (by decide +kernel)
theorem block3211_54Join_0_35 : part kit data 2 1 1 [10, 80, 288] (win p32_54 0 35) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=16) (m:=19) block3211_54_0_16 block3211_54Join_16_35 (by decide +kernel)
theorem head3211_54 : [[10, 80, 288]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_54) (n:=35) (by decide +kernel) block3211_54Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_54Unit : (win reps3 54 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 54 1 = [[10, 80, 288]] by decide +kernel]
  exact head3211_54

end EFL13M33Three.QuadNine.OddFour.Tables.Y1

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y1
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_55_0_17 : part kit data 2 1 1 [10, 129, 260] (win p32_55 0 17) 9999272560748485783175613688699983188652420226807 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_55_17_34 : part kit data 2 1 1 [10, 129, 260] (win p32_55 17 17) 2441744562320211122551247603642603236216551239647 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_55_34_35 : part kit data 2 1 1 [10, 129, 260] (win p32_55 34 1) 11697722090949317836299212768581026795209737376772 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_55Join_17_35 : part kit data 2 1 1 [10, 129, 260] (win p32_55 17 18) 14133757662328563935864480161727664169017891880927 = true :=
  splitPart (i:=17) (n:=17) (m:=1) block3211_55_17_34 block3211_55_34_35 (by decide +kernel)
theorem block3211_55Join_0_35 : part kit data 2 1 1 [10, 129, 260] (win p32_55 0 35) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=18) block3211_55_0_17 block3211_55Join_17_35 (by decide +kernel)
theorem head3211_55 : [[10, 129, 260]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_55) (n:=35) (by decide +kernel) block3211_55Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_55Unit : (win reps3 55 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 55 1 = [[10, 129, 260]] by decide +kernel]
  exact head3211_55
theorem block3211_56_0_18 : part kit data 2 1 1 [10, 129, 288] (win p32_56 0 18) 15140218049147381844677182185042536266631139557375 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_56_18_34 : part kit data 2 1 1 [10, 129, 288] (win p32_56 18 16) 20375035526727895057123514148691996717866221135 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_56_34_40 : part kit data 2 1 1 [10, 129, 288] (win p32_56 34 6) 8263063371428014684383097909044344280468869496556 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_56Join_18_40 : part kit data 2 1 1 [10, 129, 288] (win p32_56 18 22) 8266300153601242248749728168066186420435111313135 = true :=
  splitPart (i:=18) (n:=16) (m:=6) block3211_56_18_34 block3211_56_34_40 (by decide +kernel)
theorem block3211_56Join_0_40 : part kit data 2 1 1 [10, 129, 288] (win p32_56 0 40) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=18) (m:=22) block3211_56_0_18 block3211_56Join_18_40 (by decide +kernel)
theorem head3211_56 : [[10, 129, 288]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_56) (n:=40) (by decide +kernel) block3211_56Join_0_40) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_56Unit : (win reps3 56 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 56 1 = [[10, 129, 288]] by decide +kernel]
  exact head3211_56
theorem block3211_57_0_17 : part kit data 2 1 1 [10, 132, 257] (win p32_57 0 17) 11649186084990292943374701546754019913262023311327 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_57_17_34 : part kit data 2 1 1 [10, 132, 257] (win p32_57 17 17) 16668612452193887048515987338831317561168317120447 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_57Join_0_34 : part kit data 2 1 1 [10, 132, 257] (win p32_57 0 34) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=17) block3211_57_0_17 block3211_57_17_34 (by decide +kernel)
theorem head3211_57 : [[10, 132, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_57) (n:=34) (by decide +kernel) block3211_57Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_57Unit : (win reps3 57 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 57 1 = [[10, 132, 257]] by decide +kernel]
  exact head3211_57
theorem block3211_58_0_17 : part kit data 2 1 1 [10, 132, 288] (win p32_58 0 17) 17146574917264825792721536507940003438357374828543 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_58_17_33 : part kit data 2 1 1 [10, 132, 288] (win p32_58 17 16) 1313307740035149543446340636952247072898065546399 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_58_33_42 : part kit data 2 1 1 [10, 132, 288] (win p32_58 33 9) 6694198479132264077086379136304213899173764857277 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_58Join_17_42 : part kit data 2 1 1 [10, 132, 288] (win p32_58 17 25) 7253874720147194394599329089664618665549805845951 = true :=
  splitPart (i:=17) (n:=16) (m:=9) block3211_58_17_33 block3211_58_33_42 (by decide +kernel)
theorem block3211_58Join_0_42 : part kit data 2 1 1 [10, 132, 288] (win p32_58 0 42) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=25) block3211_58_0_17 block3211_58Join_17_42 (by decide +kernel)
theorem head3211_58 : [[10, 132, 288]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_58) (n:=42) (by decide +kernel) block3211_58Join_0_42) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_58Unit : (win reps3 58 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 58 1 = [[10, 132, 288]] by decide +kernel]
  exact head3211_58
theorem block3211_59_0_18 : part kit data 2 1 1 [24, 33, 66] (win p32_59 0 18) 7843812092756756168646908329156564856714477698943 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_59_18_28 : part kit data 2 1 1 [24, 33, 66] (win p32_59 18 10) 21547501113241994742216316350164304310138240219607 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_59Join_0_28 : part kit data 2 1 1 [24, 33, 66] (win p32_59 0 28) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=18) (m:=10) block3211_59_0_18 block3211_59_18_28 (by decide +kernel)
theorem head3211_59 : [[24, 33, 66]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_59) (n:=28) (by decide +kernel) block3211_59Join_0_28) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_59Unit : (win reps3 59 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 59 1 = [[24, 33, 66]] by decide +kernel]
  exact head3211_59

end EFL13M33Three.QuadNine.OddFour.Tables.Y1

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y1
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_60_0_17 : part kit data 2 1 1 [24, 33, 258] (win p32_60 0 17) 9740853614422832912923395758074794225131123900415 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_60_17_34 : part kit data 2 1 1 [24, 33, 258] (win p32_60 17 17) 10719025166429126601171485780512348880889201032159 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_60_34_36 : part kit data 2 1 1 [24, 33, 258] (win p32_60 34 2) 19001039184216991645332399178166576713817666036576 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_60Join_17_36 : part kit data 2 1 1 [24, 33, 258] (win p32_60 17 19) 22412554770195028737158568325339205016552548072447 = true :=
  splitPart (i:=17) (n:=17) (m:=2) block3211_60_17_34 block3211_60_34_36 (by decide +kernel)
theorem block3211_60Join_0_36 : part kit data 2 1 1 [24, 33, 258] (win p32_60 0 36) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=19) block3211_60_0_17 block3211_60Join_17_36 (by decide +kernel)
theorem head3211_60 : [[24, 33, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_60) (n:=36) (by decide +kernel) block3211_60Join_0_36) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_60Unit : (win reps3 60 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 60 1 = [[24, 33, 258]] by decide +kernel]
  exact head3211_60
theorem block3211_61_0_18 : part kit data 2 1 1 [24, 65, 130] (win p32_61 0 18) 21542410908625942536294585170947779370935685988351 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_61_18_35 : part kit data 2 1 1 [24, 65, 130] (win p32_61 18 17) 9471414544362049795845815017045844549614908177163 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_61_35_39 : part kit data 2 1 1 [24, 65, 130] (win p32_61 35 4) 1534202067060931735921663377929165369935090186753 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_61Join_18_39 : part kit data 2 1 1 [24, 65, 130] (win p32_61 18 21) 10959766278911983584332953835230247661197326252811 = true :=
  splitPart (i:=18) (n:=17) (m:=4) block3211_61_18_35 block3211_61_35_39 (by decide +kernel)
theorem block3211_61Join_0_39 : part kit data 2 1 1 [24, 65, 130] (win p32_61 0 39) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=18) (m:=21) block3211_61_0_18 block3211_61Join_18_39 (by decide +kernel)
theorem head3211_61 : [[24, 65, 130]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_61) (n:=39) (by decide +kernel) block3211_61Join_0_39) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_61Unit : (win reps3 61 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 61 1 = [[24, 65, 130]] by decide +kernel]
  exact head3211_61
theorem block3211_62_0_17 : part kit data 2 1 1 [24, 65, 258] (win p32_62 0 17) 2784498175474857416653665282276830381363020398591 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_62_17_35 : part kit data 2 1 1 [24, 65, 258] (win p32_62 17 18) 20990975977650831437107984043134540103993239011327 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_62Join_0_35 : part kit data 2 1 1 [24, 65, 258] (win p32_62 0 35) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=18) block3211_62_0_17 block3211_62_17_35 (by decide +kernel)
theorem head3211_62 : [[24, 65, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_62) (n:=35) (by decide +kernel) block3211_62Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_62Unit : (win reps3 62 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 62 1 = [[24, 65, 258]] by decide +kernel]
  exact head3211_62
theorem block3211_63_0_17 : part kit data 2 1 1 [24, 65, 288] (win p32_63 0 17) 18883634286860873512328563363294342127464061337597 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_63_17_33 : part kit data 2 1 1 [24, 65, 288] (win p32_63 17 16) 22084111387682551824395040939732328323201185349375 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_63Join_0_33 : part kit data 2 1 1 [24, 65, 288] (win p32_63 0 33) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=16) block3211_63_0_17 block3211_63_17_33 (by decide +kernel)
theorem head3211_63 : [[24, 65, 288]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_63) (n:=33) (by decide +kernel) block3211_63Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_63Unit : (win reps3 63 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 63 1 = [[24, 65, 288]] by decide +kernel]
  exact head3211_63
theorem block3211_64_0_17 : part kit data 2 1 1 [24, 66, 132] (win p32_64 0 17) 1333757740221852319578750552793316745204930953215 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_64_17_35 : part kit data 2 1 1 [24, 66, 132] (win p32_64 17 18) 23329082551170359075226019679942165267687369471967 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_64_35_36 : part kit data 2 1 1 [24, 66, 132] (win p32_64 35 1) 182687710155128231836013881588002857037288808448 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_64Join_17_36 : part kit data 2 1 1 [24, 66, 132] (win p32_64 17 19) 23329082551170699211236310858494460243435054823391 = true :=
  splitPart (i:=17) (n:=18) (m:=1) block3211_64_17_35 block3211_64_35_36 (by decide +kernel)
theorem block3211_64Join_0_36 : part kit data 2 1 1 [24, 66, 132] (win p32_64 0 36) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=19) block3211_64_0_17 block3211_64Join_17_36 (by decide +kernel)
theorem head3211_64 : [[24, 66, 132]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_64) (n:=36) (by decide +kernel) block3211_64Join_0_36) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_64Unit : (win reps3 64 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 64 1 = [[24, 66, 132]] by decide +kernel]
  exact head3211_64

end EFL13M33Three.QuadNine.OddFour.Tables.Y1

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y1
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_65_0_17 : part kit data 2 1 1 [24, 66, 257] (win p32_65 0 17) 5824390767439261273270139792714167616781101826047 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_65_17_33 : part kit data 2 1 1 [24, 66, 257] (win p32_65 17 16) 22183185077290251191670563315643473850146415832927 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_65_33_37 : part kit data 2 1 1 [24, 66, 257] (win p32_65 33 4) 13212868210157902167686199946700655799110617131290 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_65Join_17_37 : part kit data 2 1 1 [24, 66, 257] (win p32_65 17 20) 22196152960623199345809620903494600603946110021471 = true :=
  splitPart (i:=17) (n:=16) (m:=4) block3211_65_17_33 block3211_65_33_37 (by decide +kernel)
theorem block3211_65Join_0_37 : part kit data 2 1 1 [24, 66, 257] (win p32_65 0 37) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=20) block3211_65_0_17 block3211_65Join_17_37 (by decide +kernel)
theorem head3211_65 : [[24, 66, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_65) (n:=37) (by decide +kernel) block3211_65Join_0_37) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_65Unit : (win reps3 65 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 65 1 = [[24, 66, 257]] by decide +kernel]
  exact head3211_65
theorem block3211_66_0_17 : part kit data 2 1 1 [24, 66, 260] (win p32_66 0 17) 20301152700988807563416020105793176998668197167039 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_66_17_34 : part kit data 2 1 1 [24, 66, 260] (win p32_66 17 17) 22088294181630168058523082155674159044306357974879 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_66_34_35 : part kit data 2 1 1 [24, 66, 260] (win p32_66 34 1) 3222501237330975625072572413603665041168744960 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_66Join_17_35 : part kit data 2 1 1 [24, 66, 260] (win p32_66 17 18) 22091516639311355733567034066964556732543972144991 = true :=
  splitPart (i:=17) (n:=17) (m:=1) block3211_66_17_34 block3211_66_34_35 (by decide +kernel)
theorem block3211_66Join_0_35 : part kit data 2 1 1 [24, 66, 260] (win p32_66 0 35) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=18) block3211_66_0_17 block3211_66Join_17_35 (by decide +kernel)
theorem head3211_66 : [[24, 66, 260]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_66) (n:=35) (by decide +kernel) block3211_66Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_66Unit : (win reps3 66 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 66 1 = [[24, 66, 260]] by decide +kernel]
  exact head3211_66
theorem block3211_67_0_16 : part kit data 2 1 1 [24, 66, 288] (win p32_67 0 16) 18925510991983356973176627918402457261359931176895 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_67_16_33 : part kit data 2 1 1 [24, 66, 288] (win p32_67 16 17) 5843927003982165308858279172978215764851425017599 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_67_33_36 : part kit data 2 1 1 [24, 66, 288] (win p32_67 33 3) 11696924924889485647851365532682366066607870586951 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_67Join_16_36 : part kit data 2 1 1 [24, 66, 288] (win p32_67 16 20) 17537997346373953105106389804834426377573546852095 = true :=
  splitPart (i:=16) (n:=17) (m:=3) block3211_67_16_33 block3211_67_33_36 (by decide +kernel)
theorem block3211_67Join_0_36 : part kit data 2 1 1 [24, 66, 288] (win p32_67 0 36) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=16) (m:=20) block3211_67_0_16 block3211_67Join_16_36 (by decide +kernel)
theorem head3211_67 : [[24, 66, 288]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_67) (n:=36) (by decide +kernel) block3211_67Join_0_36) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_67Unit : (win reps3 67 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 67 1 = [[24, 66, 288]] by decide +kernel]
  exact head3211_67
theorem block3211_68_0_16 : part kit data 2 1 1 [33, 66, 132] (win p32_68 0 16) 5357676502807352946843126990455262152334795341823 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_68_16_33 : part kit data 2 1 1 [33, 66, 132] (win p32_68 16 17) 7247830988204885437599018143019880965174192240861 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_68_33_34 : part kit data 2 1 1 [33, 66, 132] (win p32_68 33 1) 11692013104091741219058251602633857040354676052352 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_68Join_16_34 : part kit data 2 1 1 [33, 66, 132] (win p32_68 16 18) 18939844086852108783228496804750145122421655206365 = true :=
  splitPart (i:=16) (n:=17) (m:=1) block3211_68_16_33 block3211_68_33_34 (by decide +kernel)
theorem block3211_68Join_0_34 : part kit data 2 1 1 [33, 66, 132] (win p32_68 0 34) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=16) (m:=18) block3211_68_0_16 block3211_68Join_16_34 (by decide +kernel)
theorem head3211_68 : [[33, 66, 132]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_68) (n:=34) (by decide +kernel) block3211_68Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_68Unit : (win reps3 68 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 68 1 = [[33, 66, 132]] by decide +kernel]
  exact head3211_68
theorem block3211_69_0_16 : part kit data 2 1 1 [33, 66, 136] (win p32_69 0 16) 9543642844297628167760598792064033432982303801342 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_69_16_33 : part kit data 2 1 1 [33, 66, 136] (win p32_69 16 17) 22610241381235958239336326334673627469133341785815 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_69Join_0_33 : part kit data 2 1 1 [33, 66, 136] (win p32_69 0 33) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=16) (m:=17) block3211_69_0_16 block3211_69_16_33 (by decide +kernel)
theorem head3211_69 : [[33, 66, 136]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_69) (n:=33) (by decide +kernel) block3211_69Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_69Unit : (win reps3 69 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 69 1 = [[33, 66, 136]] by decide +kernel]
  exact head3211_69

end EFL13M33Three.QuadNine.OddFour.Tables.Y1

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y1
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_70_0_16 : part kit data 2 1 1 [33, 66, 260] (win p32_70 0 16) 6503577548834194194897728069655401489206825450463 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_70_16_33 : part kit data 2 1 1 [33, 66, 260] (win p32_70 16 17) 8311933747715226146079930397681919125652518726143 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_70_33_37 : part kit data 2 1 1 [33, 66, 260] (win p32_70 33 4) 20465215517175151533926320839460774329195224061838 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_70Join_16_37 : part kit data 2 1 1 [33, 66, 260] (win p32_70 16 21) 22927306932947434738754026373330273684376199888895 = true :=
  splitPart (i:=16) (n:=17) (m:=4) block3211_70_16_33 block3211_70_33_37 (by decide +kernel)
theorem block3211_70Join_0_37 : part kit data 2 1 1 [33, 66, 260] (win p32_70 0 37) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=16) (m:=21) block3211_70_0_16 block3211_70Join_16_37 (by decide +kernel)
theorem head3211_70 : [[33, 66, 260]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_70) (n:=37) (by decide +kernel) block3211_70Join_0_37) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_70Unit : (win reps3 70 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 70 1 = [[33, 66, 260]] by decide +kernel]
  exact head3211_70
theorem block3211_71_0_16 : part kit data 2 1 1 [33, 80, 136] (win p32_71 0 16) 21388723527031354686676765480002315685924395761662 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_71_16_33 : part kit data 2 1 1 [33, 80, 136] (win p32_71 16 17) 20990519106136302135118370450950834854938447642447 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_71_33_40 : part kit data 2 1 1 [33, 80, 136] (win p32_71 33 7) 10420113918915089213438062341781674112260922621767 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_71Join_16_40 : part kit data 2 1 1 [33, 80, 136] (win p32_71 16 24) 22640418955380735308917177288235258107292773515087 = true :=
  splitPart (i:=16) (n:=17) (m:=7) block3211_71_16_33 block3211_71_33_40 (by decide +kernel)
theorem block3211_71Join_0_40 : part kit data 2 1 1 [33, 80, 136] (win p32_71 0 40) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=16) (m:=24) block3211_71_0_16 block3211_71Join_16_40 (by decide +kernel)
theorem head3211_71 : [[33, 80, 136]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_71) (n:=40) (by decide +kernel) block3211_71Join_0_40) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_71Unit : (win reps3 71 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 71 1 = [[33, 80, 136]] by decide +kernel]
  exact head3211_71
theorem block3211_72_0_17 : part kit data 2 1 1 [33, 80, 258] (win p32_72 0 17) 23351175895553732404414533276452625717636443668479 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_72_17_33 : part kit data 2 1 1 [33, 80, 258] (win p32_72 17 16) 9138570001510645510616106047253172943206800610047 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_72_33_39 : part kit data 2 1 1 [33, 80, 258] (win p32_72 33 6) 4600622168721592313061975824695936815843208556622 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_72Join_17_39 : part kit data 2 1 1 [33, 80, 258] (win p32_72 17 22) 10812732258286588226665150284534513480341276062463 = true :=
  splitPart (i:=17) (n:=16) (m:=6) block3211_72_17_33 block3211_72_33_39 (by decide +kernel)
theorem block3211_72Join_0_39 : part kit data 2 1 1 [33, 80, 258] (win p32_72 0 39) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=22) block3211_72_0_17 block3211_72Join_17_39 (by decide +kernel)
theorem head3211_72 : [[33, 80, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_72) (n:=39) (by decide +kernel) block3211_72Join_0_39) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_72Unit : (win reps3 72 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 72 1 = [[33, 80, 258]] by decide +kernel]
  exact head3211_72
theorem block3211_73_0_17 : part kit data 2 1 1 [40, 65, 130] (win p32_73 0 17) 3744043933269761461480930652263443903795391625215 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_73_17_34 : part kit data 2 1 1 [40, 65, 130] (win p32_73 17 17) 19709917750757434567734445991063912678926515699703 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_73Join_0_34 : part kit data 2 1 1 [40, 65, 130] (win p32_73 0 34) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=17) block3211_73_0_17 block3211_73_17_34 (by decide +kernel)
theorem head3211_73 : [[40, 65, 130]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_73) (n:=34) (by decide +kernel) block3211_73Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_73Unit : (win reps3 73 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 73 1 = [[40, 65, 130]] by decide +kernel]
  exact head3211_73
theorem block3211_74_0_16 : part kit data 2 1 1 [40, 65, 258] (win p32_74 0 16) 15292857482929740043975622227906050066189127778303 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_74_16_33 : part kit data 2 1 1 [40, 65, 258] (win p32_74 16 17) 9188658076679309177241364652241525304237670324127 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_74_33_38 : part kit data 2 1 1 [40, 65, 258] (win p32_74 33 5) 2613751176293878300231839120620002989888396872030 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_74Join_16_38 : part kit data 2 1 1 [40, 65, 258] (win p32_74 16 22) 11382783795294272389138764842630110042207354150879 = true :=
  splitPart (i:=16) (n:=17) (m:=5) block3211_74_16_33 block3211_74_33_38 (by decide +kernel)
theorem block3211_74Join_0_38 : part kit data 2 1 1 [40, 65, 258] (win p32_74 0 38) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=16) (m:=22) block3211_74_0_16 block3211_74Join_16_38 (by decide +kernel)
theorem head3211_74 : [[40, 65, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_74) (n:=38) (by decide +kernel) block3211_74Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_74Unit : (win reps3 74 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 74 1 = [[40, 65, 258]] by decide +kernel]
  exact head3211_74

end EFL13M33Three.QuadNine.OddFour.Tables.Y1

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y1
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_75_0_17 : part kit data 2 1 1 [40, 66, 129] (win p32_75 0 17) 3539162746915652271622876127906643973203755532255 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_75_17_32 : part kit data 2 1 1 [40, 66, 129] (win p32_75 17 15) 20047544108985042087473350281328455528752072228542 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_75Join_0_32 : part kit data 2 1 1 [40, 66, 129] (win p32_75 0 32) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=15) block3211_75_0_17 block3211_75_17_32 (by decide +kernel)
theorem head3211_75 : [[40, 66, 129]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_75) (n:=32) (by decide +kernel) block3211_75Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_75Unit : (win reps3 75 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 75 1 = [[40, 66, 129]] by decide +kernel]
  exact head3211_75
theorem block3211_76_0_16 : part kit data 2 1 1 [40, 66, 132] (win p32_76 0 16) 932855807004297525419592066120875976321923022462 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_76_16_32 : part kit data 2 1 1 [40, 66, 132] (win p32_76 16 16) 22279900663434314409542743044320532974743096056734 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_76_32_34 : part kit data 2 1 1 [40, 66, 132] (win p32_76 32 2) 3379722587923050369843174374467462692449169523721 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_76Join_16_34 : part kit data 2 1 1 [40, 66, 132] (win p32_76 16 18) 22645276118747695009929521497805702744362805354399 = true :=
  splitPart (i:=16) (n:=16) (m:=2) block3211_76_16_32 block3211_76_32_34 (by decide +kernel)
theorem block3211_76Join_0_34 : part kit data 2 1 1 [40, 66, 132] (win p32_76 0 34) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=16) (m:=18) block3211_76_0_16 block3211_76Join_16_34 (by decide +kernel)
theorem head3211_76 : [[40, 66, 132]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_76) (n:=34) (by decide +kernel) block3211_76Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_76Unit : (win reps3 76 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 76 1 = [[40, 66, 132]] by decide +kernel]
  exact head3211_76
theorem block3211_77_0_17 : part kit data 2 1 1 [40, 66, 257] (win p32_77 0 17) 11297663532682432286791278504053889528883702661118 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_77_17_33 : part kit data 2 1 1 [40, 66, 257] (win p32_77 17 16) 20653592204559682552800365672602768289055010125695 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_77_33_37 : part kit data 2 1 1 [40, 66, 257] (win p32_77 33 4) 585175019445076954972281461846392777077078192138 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_77Join_17_37 : part kit data 2 1 1 [40, 66, 257] (win p32_77 17 20) 21053224784394189730013167520949225169560924845951 = true :=
  splitPart (i:=17) (n:=16) (m:=4) block3211_77_17_33 block3211_77_33_37 (by decide +kernel)
theorem block3211_77Join_0_37 : part kit data 2 1 1 [40, 66, 257] (win p32_77 0 37) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=20) block3211_77_0_17 block3211_77Join_17_37 (by decide +kernel)
theorem head3211_77 : [[40, 66, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_77) (n:=37) (by decide +kernel) block3211_77Join_0_37) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_77Unit : (win reps3 77 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 77 1 = [[40, 66, 257]] by decide +kernel]
  exact head3211_77
theorem block3211_78_0_18 : part kit data 2 1 1 [40, 66, 260] (win p32_78 0 18) 6816440277041897995469903788265226389016633376767 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_78_18_35 : part kit data 2 1 1 [40, 66, 260] (win p32_78 18 17) 22465687079628803355656521471111480874072250709823 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_78Join_0_35 : part kit data 2 1 1 [40, 66, 260] (win p32_78 0 35) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=18) (m:=17) block3211_78_0_18 block3211_78_18_35 (by decide +kernel)
theorem head3211_78 : [[40, 66, 260]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_78) (n:=35) (by decide +kernel) block3211_78Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_78Unit : (win reps3 78 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 78 1 = [[40, 66, 260]] by decide +kernel]
  exact head3211_78
theorem block3211_79_0_18 : part kit data 2 1 1 [40, 80, 129] (win p32_79 0 18) 10592941282343857166426345413512968741287570169855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_79_18_31 : part kit data 2 1 1 [40, 80, 129] (win p32_79 18 13) 21578532056977089685759736115869743864518358856702 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_79Join_0_31 : part kit data 2 1 1 [40, 80, 129] (win p32_79 0 31) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=18) (m:=13) block3211_79_0_18 block3211_79_18_31 (by decide +kernel)
theorem head3211_79 : [[40, 80, 129]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_79) (n:=31) (by decide +kernel) block3211_79Join_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_79Unit : (win reps3 79 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 79 1 = [[40, 80, 129]] by decide +kernel]
  exact head3211_79

end EFL13M33Three.QuadNine.OddFour.Tables.Y1

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y1
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_80_0_18 : part kit data 2 1 1 [40, 80, 130] (win p32_80 0 18) 19169353205935157890144025220487731486555425996799 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_80_18_34 : part kit data 2 1 1 [40, 80, 130] (win p32_80 18 16) 3452461418906212172535683085280735961275461172939 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_80_34_38 : part kit data 2 1 1 [40, 80, 130] (win p32_80 34 4) 1024078096809156117251876565606485967197962388200 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_80Join_18_38 : part kit data 2 1 1 [40, 80, 130] (win p32_80 18 20) 4384459738790633724243390378004669936008889794283 = true :=
  splitPart (i:=18) (n:=16) (m:=4) block3211_80_18_34 block3211_80_34_38 (by decide +kernel)
theorem block3211_80Join_0_38 : part kit data 2 1 1 [40, 80, 130] (win p32_80 0 38) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=18) (m:=20) block3211_80_0_18 block3211_80Join_18_38 (by decide +kernel)
theorem head3211_80 : [[40, 80, 130]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_80) (n:=38) (by decide +kernel) block3211_80Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_80Unit : (win reps3 80 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 80 1 = [[40, 80, 130]] by decide +kernel]
  exact head3211_80
theorem block3211_81_0_16 : part kit data 2 1 1 [40, 80, 257] (win p32_81 0 16) 15344339535575649307312297341598466864893518675963 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_81_16_32 : part kit data 2 1 1 [40, 80, 257] (win p32_81 16 16) 11674883749787196403765352611722027068919965023071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_81Join_0_32 : part kit data 2 1 1 [40, 80, 257] (win p32_81 0 32) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=16) (m:=16) block3211_81_0_16 block3211_81_16_32 (by decide +kernel)
theorem head3211_81 : [[40, 80, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_81) (n:=32) (by decide +kernel) block3211_81Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_81Unit : (win reps3 81 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 81 1 = [[40, 80, 257]] by decide +kernel]
  exact head3211_81
theorem block3211_82_0_17 : part kit data 2 1 1 [40, 80, 258] (win p32_82 0 17) 21054750605053494710123646419455500321272306063231 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_82_17_34 : part kit data 2 1 1 [40, 80, 258] (win p32_82 17 17) 11486399443725416540019719845343317895935644105471 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_82Join_0_34 : part kit data 2 1 1 [40, 80, 258] (win p32_82 0 34) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=17) block3211_82_0_17 block3211_82_17_34 (by decide +kernel)
theorem head3211_82 : [[40, 80, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_82) (n:=34) (by decide +kernel) block3211_82Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_82Unit : (win reps3 82 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 82 1 = [[40, 80, 258]] by decide +kernel]
  exact head3211_82
theorem block3211_83_0_17 : part kit data 2 1 1 [40, 129, 258] (win p32_83 0 17) 4292886655121401377057341389960055223897382977535 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_83_17_32 : part kit data 2 1 1 [40, 129, 258] (win p32_83 17 15) 22434124390261529956930376332091922967231098452831 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_83Join_0_32 : part kit data 2 1 1 [40, 129, 258] (win p32_83 0 32) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=15) block3211_83_0_17 block3211_83_17_32 (by decide +kernel)
theorem head3211_83 : [[40, 129, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_83) (n:=32) (by decide +kernel) block3211_83Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_83Unit : (win reps3 83 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 83 1 = [[40, 129, 258]] by decide +kernel]
  exact head3211_83
theorem block3211_84_0_17 : part kit data 2 1 1 [40, 130, 257] (win p32_84 0 17) 18752601022490730586248060561439787500024557991423 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_84_17_33 : part kit data 2 1 1 [40, 130, 257] (win p32_84 17 16) 11322654184580641734421833574610951924597561093999 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_84Join_0_33 : part kit data 2 1 1 [40, 130, 257] (win p32_84 0 33) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=16) block3211_84_0_17 block3211_84_17_33 (by decide +kernel)
theorem head3211_84 : [[40, 130, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_84) (n:=33) (by decide +kernel) block3211_84Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_84Unit : (win reps3 84 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 84 1 = [[40, 130, 257]] by decide +kernel]
  exact head3211_84

end EFL13M33Three.QuadNine.OddFour.Tables.Y1
set_option Elab.async false

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y1
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_85_0_17 : part kit data 2 1 1 [40, 130, 260] (win p32_85 0 17) 21245552151320118384362779950371265713062077792255 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_85_17_32 : part kit data 2 1 1 [40, 130, 260] (win p32_85 17 15) 6114733919452546733228100945021900678591904996654 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_85_32_38 : part kit data 2 1 1 [40, 130, 260] (win p32_85 32 6) 1989680502176805691778194610688591896557087802191 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_85Join_17_38 : part kit data 2 1 1 [40, 130, 260] (win p32_85 17 21) 8035906182696766429466512438864977660953980034927 = true :=
  splitPart (i:=17) (n:=15) (m:=6) block3211_85_17_32 block3211_85_32_38 (by decide +kernel)
theorem block3211_85Join_0_38 : part kit data 2 1 1 [40, 130, 260] (win p32_85 0 38) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=21) block3211_85_0_17 block3211_85Join_17_38 (by decide +kernel)
theorem head3211_85 : [[40, 130, 260]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_85) (n:=38) (by decide +kernel) block3211_85Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_85Unit : (win reps3 85 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 85 1 = [[40, 130, 260]] by decide +kernel]
  exact head3211_85
theorem block3211_86_0_19 : part kit data 2 1 1 [65, 130, 260] (win p32_86 0 19) 11483629757767096036158657140203607701717906358015 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_86_19_32 : part kit data 2 1 1 [65, 130, 260] (win p32_86 19 13) 17797962356572272117107417699097645762927303981911 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_86Join_0_32 : part kit data 2 1 1 [65, 130, 260] (win p32_86 0 32) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=19) (m:=13) block3211_86_0_19 block3211_86_19_32 (by decide +kernel)
theorem head3211_86 : [[65, 130, 260]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_86) (n:=32) (by decide +kernel) block3211_86Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_86Unit : (win reps3 86 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 86 1 = [[65, 130, 260]] by decide +kernel]
  exact head3211_86
theorem block3211_87_0_18 : part kit data 2 1 1 [65, 130, 288] (win p32_87 0 18) 5472279472802297822975878785548653551724766166975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_87_18_34 : part kit data 2 1 1 [65, 130, 288] (win p32_87 18 16) 7281522678831932108441493320015126375243070832281 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_87_34_35 : part kit data 2 1 1 [65, 130, 288] (win p32_87 34 1) 11785051809019157873995671354820529612438802407745 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_87Join_18_35 : part kit data 2 1 1 [65, 130, 288] (win p32_87 18 17) 18973803386421537826619350182530035255082596958169 = true :=
  splitPart (i:=18) (n:=16) (m:=1) block3211_87_18_34 block3211_87_34_35 (by decide +kernel)
theorem block3211_87Join_0_35 : part kit data 2 1 1 [65, 130, 288] (win p32_87 0 35) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=18) (m:=17) block3211_87_0_18 block3211_87Join_18_35 (by decide +kernel)
theorem head3211_87 : [[65, 130, 288]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_87) (n:=35) (by decide +kernel) block3211_87Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_87Unit : (win reps3 87 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 87 1 = [[65, 130, 288]] by decide +kernel]
  exact head3211_87
theorem block3211_88_0_18 : part kit data 2 1 1 [65, 136, 258] (win p32_88 0 18) 11475019435133087832966638467861556769874392383487 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_88_18_31 : part kit data 2 1 1 [65, 136, 258] (win p32_88 18 13) 22508197803790420757432164511405752066208117518303 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_88Join_0_31 : part kit data 2 1 1 [65, 136, 258] (win p32_88 0 31) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=18) (m:=13) block3211_88_0_18 block3211_88_18_31 (by decide +kernel)
theorem head3211_88 : [[65, 136, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_88) (n:=31) (by decide +kernel) block3211_88Join_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_88Unit : (win reps3 88 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 88 1 = [[65, 136, 258]] by decide +kernel]
  exact head3211_88
theorem block3211_89_0_17 : part kit data 2 1 1 [65, 136, 288] (win p32_89 0 17) 22593783605504594054488395844463068958457031557111 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_89_17_34 : part kit data 2 1 1 [65, 136, 288] (win p32_89 17 17) 21374104413521075463160100171103872245255428374015 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_89Join_0_34 : part kit data 2 1 1 [65, 136, 288] (win p32_89 0 34) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=17) block3211_89_0_17 block3211_89_17_34 (by decide +kernel)
theorem head3211_89 : [[65, 136, 288]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_89) (n:=34) (by decide +kernel) block3211_89Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_89Unit : (win reps3 89 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 89 1 = [[65, 136, 288]] by decide +kernel]
  exact head3211_89

end EFL13M33Three.QuadNine.OddFour.Tables.Y1

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y1
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_90_0_17 : part kit data 2 1 1 [66, 132, 257] (win p32_90 0 17) 13147446493578000478296910668895594769779418722303 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_90_17_33 : part kit data 2 1 1 [66, 132, 257] (win p32_90 17 16) 5352771035510263037101856542748824382626038005167 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_90_33_36 : part kit data 2 1 1 [66, 132, 257] (win p32_90 33 3) 7491178556019225111474667508594251251653322345268 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_90Join_17_36 : part kit data 2 1 1 [66, 132, 257] (win p32_90 17 19) 11199581805457596720513642416715306027217599840191 = true :=
  splitPart (i:=17) (n:=16) (m:=3) block3211_90_17_33 block3211_90_33_36 (by decide +kernel)
theorem block3211_90Join_0_36 : part kit data 2 1 1 [66, 132, 257] (win p32_90 0 36) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=19) block3211_90_0_17 block3211_90Join_17_36 (by decide +kernel)
theorem head3211_90 : [[66, 132, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_90) (n:=36) (by decide +kernel) block3211_90Join_0_36) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_90Unit : (win reps3 90 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 90 1 = [[66, 132, 257]] by decide +kernel]
  exact head3211_90
theorem block3211_91_0_17 : part kit data 2 1 1 [66, 132, 288] (win p32_91 0 17) 16002184385169776102354400826170622406080715546623 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_91_17_34 : part kit data 2 1 1 [66, 132, 288] (win p32_91 17 17) 7279104331830249483359066180772139102326926081247 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_91_34_40 : part kit data 2 1 1 [66, 132, 288] (win p32_91 34 6) 2306553298972343271494565164338060669888097917147 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_91Join_17_40 : part kit data 2 1 1 [66, 132, 288] (win p32_91 17 23) 8763468087718932594640018564809823057584778378463 = true :=
  splitPart (i:=17) (n:=17) (m:=6) block3211_91_17_34 block3211_91_34_40 (by decide +kernel)
theorem block3211_91Join_0_40 : part kit data 2 1 1 [66, 132, 288] (win p32_91 0 40) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=23) block3211_91_0_17 block3211_91Join_17_40 (by decide +kernel)
theorem head3211_91 : [[66, 132, 288]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_91) (n:=40) (by decide +kernel) block3211_91Join_0_40) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_91Unit : (win reps3 91 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 91 1 = [[66, 132, 288]] by decide +kernel]
  exact head3211_91
theorem block3211_92_0_17 : part kit data 2 1 1 [66, 136, 257] (win p32_92 0 17) 22125550193853496610608541319587810764987551448959 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_92_17_34 : part kit data 2 1 1 [66, 136, 257] (win p32_92 17 17) 10481942343727543231186062239353629929000602168255 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_92_34_41 : part kit data 2 1 1 [66, 136, 257] (win p32_92 34 7) 5757249704956800130325380415102852287148773880779 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_92Join_17_41 : part kit data 2 1 1 [66, 136, 257] (win p32_92 17 24) 11671999399315629181116211306899236731036710730751 = true :=
  splitPart (i:=17) (n:=17) (m:=7) block3211_92_17_34 block3211_92_34_41 (by decide +kernel)
theorem block3211_92Join_0_41 : part kit data 2 1 1 [66, 136, 257] (win p32_92 0 41) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=24) block3211_92_0_17 block3211_92Join_17_41 (by decide +kernel)
theorem head3211_92 : [[66, 136, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_92) (n:=41) (by decide +kernel) block3211_92Join_0_41) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_92Unit : (win reps3 92 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 92 1 = [[66, 136, 257]] by decide +kernel]
  exact head3211_92
theorem block3211_93_0_17 : part kit data 2 1 1 [66, 136, 260] (win p32_93 0 17) 8172025490098626951912307407958448877152462962623 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_93_17_33 : part kit data 2 1 1 [66, 136, 260] (win p32_93 17 16) 22561880477380869007441037106410452652997887129565 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_93Join_0_33 : part kit data 2 1 1 [66, 136, 260] (win p32_93 0 33) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=16) block3211_93_0_17 block3211_93_17_33 (by decide +kernel)
theorem head3211_93 : [[66, 136, 260]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_93) (n:=33) (by decide +kernel) block3211_93Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_93Unit : (win reps3 93 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 93 1 = [[66, 136, 260]] by decide +kernel]
  exact head3211_93
theorem block3211_94_0_16 : part kit data 2 1 1 [66, 136, 288] (win p32_94 0 16) 23081550191859312961010750676753033920791340514719 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_94_16_32 : part kit data 2 1 1 [66, 136, 288] (win p32_94 16 16) 22234857596329115269116716036301901877306696925102 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_94_32_34 : part kit data 2 1 1 [66, 136, 288] (win p32_94 32 2) 17723160597966255405496951433074089033186954351809 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_94Join_16_34 : part kit data 2 1 1 [66, 136, 288] (win p32_94 16 18) 22236507895051632532790554447665137479148822593519 = true :=
  splitPart (i:=16) (n:=16) (m:=2) block3211_94_16_32 block3211_94_32_34 (by decide +kernel)
theorem block3211_94Join_0_34 : part kit data 2 1 1 [66, 136, 288] (win p32_94 0 34) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=16) (m:=18) block3211_94_0_16 block3211_94Join_16_34 (by decide +kernel)
theorem head3211_94 : [[66, 136, 288]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_94) (n:=34) (by decide +kernel) block3211_94Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_94Unit : (win reps3 94 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 94 1 = [[66, 136, 288]] by decide +kernel]
  exact head3211_94

end EFL13M33Three.QuadNine.OddFour.Tables.Y1

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y1
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_95_0_17 : part kit data 2 1 1 [80, 136, 257] (win p32_95 0 17) 10367517216042122714261695104132273242966983703423 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_95_17_35 : part kit data 2 1 1 [80, 136, 257] (win p32_95 17 18) 10941988380203908461213136837267234689582173453311 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_95_35_38 : part kit data 2 1 1 [80, 136, 257] (win p32_95 35 3) 22654620479436067542204852274875115440430598793030 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_95Join_17_38 : part kit data 2 1 1 [80, 136, 257] (win p32_95 17 21) 23365471583661521810301057774520060436987260960767 = true :=
  splitPart (i:=17) (n:=18) (m:=3) block3211_95_17_35 block3211_95_35_38 (by decide +kernel)
theorem block3211_95Join_0_38 : part kit data 2 1 1 [80, 136, 257] (win p32_95 0 38) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=21) block3211_95_0_17 block3211_95Join_17_38 (by decide +kernel)
theorem head3211_95 : [[80, 136, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_95) (n:=38) (by decide +kernel) block3211_95Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_95Unit : (win reps3 95 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 95 1 = [[80, 136, 257]] by decide +kernel]
  exact head3211_95
theorem block3211_96_0_17 : part kit data 2 1 1 [80, 136, 258] (win p32_96 0 17) 9408348005570148441002564303043567691251717175295 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_96_17_33 : part kit data 2 1 1 [80, 136, 258] (win p32_96 17 16) 5513425919031054417958041049986283330670801448783 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_96_33_38 : part kit data 2 1 1 [80, 136, 258] (win p32_96 33 5) 20942474071764639025009479704213099455805590021059 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_96Join_17_38 : part kit data 2 1 1 [80, 136, 258] (win p32_96 17 21) 23144239328473613523643201678466545074053903806415 = true :=
  splitPart (i:=17) (n:=16) (m:=5) block3211_96_17_33 block3211_96_33_38 (by decide +kernel)
theorem block3211_96Join_0_38 : part kit data 2 1 1 [80, 136, 258] (win p32_96 0 38) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=21) block3211_96_0_17 block3211_96Join_17_38 (by decide +kernel)
theorem head3211_96 : [[80, 136, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_96) (n:=38) (by decide +kernel) block3211_96Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_96Unit : (win reps3 96 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 96 1 = [[80, 136, 258]] by decide +kernel]
  exact head3211_96
theorem block3211_97_0_19 : part kit data 2 1 1 [80, 136, 288] (win p32_97 0 19) 22402071763903587371012050869988573946565201231839 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_97_19_33 : part kit data 2 1 1 [80, 136, 288] (win p32_97 19 14) 23286973319841724477281895044289184697681163779451 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_97Join_0_33 : part kit data 2 1 1 [80, 136, 288] (win p32_97 0 33) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=19) (m:=14) block3211_97_0_19 block3211_97_19_33 (by decide +kernel)
theorem head3211_97 : [[80, 136, 288]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_97) (n:=33) (by decide +kernel) block3211_97Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_97Unit : (win reps3 97 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 97 1 = [[80, 136, 288]] by decide +kernel]
  exact head3211_97

end EFL13M33Three.QuadNine.OddFour.Tables.Y1

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y1
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book3211Join_1_3 : (win reps3 1 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head3211_1Unit head3211_2Unit
theorem book3211Join_0_3 : (win reps3 0 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head3211_0Unit book3211Join_1_3
theorem book3211Join_4_6 : (win reps3 4 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=4) (n:=1) (m:=1) head3211_4Unit head3211_5Unit
theorem book3211Join_3_6 : (win reps3 3 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=3) (n:=1) (m:=2) head3211_3Unit book3211Join_4_6
theorem book3211Join_0_6 : (win reps3 0 6).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=3) (m:=3) book3211Join_0_3 book3211Join_3_6
theorem book3211Join_7_9 : (win reps3 7 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=7) (n:=1) (m:=1) head3211_7Unit head3211_8Unit
theorem book3211Join_6_9 : (win reps3 6 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=6) (n:=1) (m:=2) head3211_6Unit book3211Join_7_9
theorem book3211Join_10_12 : (win reps3 10 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=10) (n:=1) (m:=1) head3211_10Unit head3211_11Unit
theorem book3211Join_9_12 : (win reps3 9 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=9) (n:=1) (m:=2) head3211_9Unit book3211Join_10_12
theorem book3211Join_6_12 : (win reps3 6 6).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=6) (n:=3) (m:=3) book3211Join_6_9 book3211Join_9_12
theorem book3211Join_0_12 : (win reps3 0 12).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=6) (m:=6) book3211Join_0_6 book3211Join_6_12
theorem book3211Join_13_15 : (win reps3 13 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=13) (n:=1) (m:=1) head3211_13Unit head3211_14Unit
theorem book3211Join_12_15 : (win reps3 12 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=12) (n:=1) (m:=2) head3211_12Unit book3211Join_13_15
theorem book3211Join_16_18 : (win reps3 16 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=16) (n:=1) (m:=1) head3211_16Unit head3211_17Unit
theorem book3211Join_15_18 : (win reps3 15 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=15) (n:=1) (m:=2) head3211_15Unit book3211Join_16_18
theorem book3211Join_12_18 : (win reps3 12 6).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=12) (n:=3) (m:=3) book3211Join_12_15 book3211Join_15_18
theorem book3211Join_19_21 : (win reps3 19 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=19) (n:=1) (m:=1) head3211_19Unit head3211_20Unit
theorem book3211Join_18_21 : (win reps3 18 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=18) (n:=1) (m:=2) head3211_18Unit book3211Join_19_21
theorem book3211Join_22_24 : (win reps3 22 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=22) (n:=1) (m:=1) head3211_22Unit head3211_23Unit
theorem book3211Join_21_24 : (win reps3 21 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=21) (n:=1) (m:=2) head3211_21Unit book3211Join_22_24
theorem book3211Join_18_24 : (win reps3 18 6).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=18) (n:=3) (m:=3) book3211Join_18_21 book3211Join_21_24
theorem book3211Join_12_24 : (win reps3 12 12).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=12) (n:=6) (m:=6) book3211Join_12_18 book3211Join_18_24
theorem book3211Join_0_24 : (win reps3 0 24).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=12) (m:=12) book3211Join_0_12 book3211Join_12_24
theorem book3211Join_25_27 : (win reps3 25 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=25) (n:=1) (m:=1) head3211_25Unit head3211_26Unit
theorem book3211Join_24_27 : (win reps3 24 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=24) (n:=1) (m:=2) head3211_24Unit book3211Join_25_27
theorem book3211Join_28_30 : (win reps3 28 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=28) (n:=1) (m:=1) head3211_28Unit head3211_29Unit
theorem book3211Join_27_30 : (win reps3 27 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=27) (n:=1) (m:=2) head3211_27Unit book3211Join_28_30
theorem book3211Join_24_30 : (win reps3 24 6).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=24) (n:=3) (m:=3) book3211Join_24_27 book3211Join_27_30
theorem book3211Join_31_33 : (win reps3 31 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=31) (n:=1) (m:=1) head3211_31Unit head3211_32Unit
theorem book3211Join_30_33 : (win reps3 30 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=30) (n:=1) (m:=2) head3211_30Unit book3211Join_31_33
theorem book3211Join_34_36 : (win reps3 34 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=34) (n:=1) (m:=1) head3211_34Unit head3211_35Unit
theorem book3211Join_33_36 : (win reps3 33 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=33) (n:=1) (m:=2) head3211_33Unit book3211Join_34_36
theorem book3211Join_30_36 : (win reps3 30 6).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=30) (n:=3) (m:=3) book3211Join_30_33 book3211Join_33_36
theorem book3211Join_24_36 : (win reps3 24 12).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=24) (n:=6) (m:=6) book3211Join_24_30 book3211Join_30_36
theorem book3211Join_37_39 : (win reps3 37 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=37) (n:=1) (m:=1) head3211_37Unit head3211_38Unit
theorem book3211Join_36_39 : (win reps3 36 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=36) (n:=1) (m:=2) head3211_36Unit book3211Join_37_39
theorem book3211Join_40_42 : (win reps3 40 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=40) (n:=1) (m:=1) head3211_40Unit head3211_41Unit
theorem book3211Join_39_42 : (win reps3 39 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=39) (n:=1) (m:=2) head3211_39Unit book3211Join_40_42
theorem book3211Join_36_42 : (win reps3 36 6).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=36) (n:=3) (m:=3) book3211Join_36_39 book3211Join_39_42
theorem book3211Join_43_45 : (win reps3 43 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=43) (n:=1) (m:=1) head3211_43Unit head3211_44Unit
theorem book3211Join_42_45 : (win reps3 42 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=42) (n:=1) (m:=2) head3211_42Unit book3211Join_43_45
theorem book3211Join_45_47 : (win reps3 45 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=45) (n:=1) (m:=1) head3211_45Unit head3211_46Unit
theorem book3211Join_47_49 : (win reps3 47 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=47) (n:=1) (m:=1) head3211_47Unit head3211_48Unit
theorem book3211Join_45_49 : (win reps3 45 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=45) (n:=2) (m:=2) book3211Join_45_47 book3211Join_47_49
theorem book3211Join_42_49 : (win reps3 42 7).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=42) (n:=3) (m:=4) book3211Join_42_45 book3211Join_45_49
theorem book3211Join_36_49 : (win reps3 36 13).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=36) (n:=6) (m:=7) book3211Join_36_42 book3211Join_42_49
theorem book3211Join_24_49 : (win reps3 24 25).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=24) (n:=12) (m:=13) book3211Join_24_36 book3211Join_36_49
theorem book3211Join_0_49 : (win reps3 0 49).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=24) (m:=25) book3211Join_0_24 book3211Join_24_49
theorem book3211Join_50_52 : (win reps3 50 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=50) (n:=1) (m:=1) head3211_50Unit head3211_51Unit
theorem book3211Join_49_52 : (win reps3 49 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=49) (n:=1) (m:=2) head3211_49Unit book3211Join_50_52
theorem book3211Join_53_55 : (win reps3 53 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=53) (n:=1) (m:=1) head3211_53Unit head3211_54Unit
theorem book3211Join_52_55 : (win reps3 52 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=52) (n:=1) (m:=2) head3211_52Unit book3211Join_53_55
theorem book3211Join_49_55 : (win reps3 49 6).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=49) (n:=3) (m:=3) book3211Join_49_52 book3211Join_52_55
theorem book3211Join_56_58 : (win reps3 56 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=56) (n:=1) (m:=1) head3211_56Unit head3211_57Unit
theorem book3211Join_55_58 : (win reps3 55 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=55) (n:=1) (m:=2) head3211_55Unit book3211Join_56_58
theorem book3211Join_59_61 : (win reps3 59 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=59) (n:=1) (m:=1) head3211_59Unit head3211_60Unit
theorem book3211Join_58_61 : (win reps3 58 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=58) (n:=1) (m:=2) head3211_58Unit book3211Join_59_61
theorem book3211Join_55_61 : (win reps3 55 6).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=55) (n:=3) (m:=3) book3211Join_55_58 book3211Join_58_61
theorem book3211Join_49_61 : (win reps3 49 12).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=49) (n:=6) (m:=6) book3211Join_49_55 book3211Join_55_61
theorem book3211Join_62_64 : (win reps3 62 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=62) (n:=1) (m:=1) head3211_62Unit head3211_63Unit
theorem book3211Join_61_64 : (win reps3 61 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=61) (n:=1) (m:=2) head3211_61Unit book3211Join_62_64
theorem book3211Join_65_67 : (win reps3 65 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=65) (n:=1) (m:=1) head3211_65Unit head3211_66Unit
theorem book3211Join_64_67 : (win reps3 64 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=64) (n:=1) (m:=2) head3211_64Unit book3211Join_65_67
theorem book3211Join_61_67 : (win reps3 61 6).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=61) (n:=3) (m:=3) book3211Join_61_64 book3211Join_64_67
theorem book3211Join_68_70 : (win reps3 68 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=68) (n:=1) (m:=1) head3211_68Unit head3211_69Unit
theorem book3211Join_67_70 : (win reps3 67 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=67) (n:=1) (m:=2) head3211_67Unit book3211Join_68_70
theorem book3211Join_71_73 : (win reps3 71 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=71) (n:=1) (m:=1) head3211_71Unit head3211_72Unit
theorem book3211Join_70_73 : (win reps3 70 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=70) (n:=1) (m:=2) head3211_70Unit book3211Join_71_73
theorem book3211Join_67_73 : (win reps3 67 6).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=67) (n:=3) (m:=3) book3211Join_67_70 book3211Join_70_73
theorem book3211Join_61_73 : (win reps3 61 12).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=61) (n:=6) (m:=6) book3211Join_61_67 book3211Join_67_73
theorem book3211Join_49_73 : (win reps3 49 24).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=49) (n:=12) (m:=12) book3211Join_49_61 book3211Join_61_73
theorem book3211Join_74_76 : (win reps3 74 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=74) (n:=1) (m:=1) head3211_74Unit head3211_75Unit
theorem book3211Join_73_76 : (win reps3 73 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=73) (n:=1) (m:=2) head3211_73Unit book3211Join_74_76
theorem book3211Join_77_79 : (win reps3 77 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=77) (n:=1) (m:=1) head3211_77Unit head3211_78Unit
theorem book3211Join_76_79 : (win reps3 76 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=76) (n:=1) (m:=2) head3211_76Unit book3211Join_77_79
theorem book3211Join_73_79 : (win reps3 73 6).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=73) (n:=3) (m:=3) book3211Join_73_76 book3211Join_76_79
theorem book3211Join_80_82 : (win reps3 80 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=80) (n:=1) (m:=1) head3211_80Unit head3211_81Unit
theorem book3211Join_79_82 : (win reps3 79 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=79) (n:=1) (m:=2) head3211_79Unit book3211Join_80_82
theorem book3211Join_83_85 : (win reps3 83 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=83) (n:=1) (m:=1) head3211_83Unit head3211_84Unit
theorem book3211Join_82_85 : (win reps3 82 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=82) (n:=1) (m:=2) head3211_82Unit book3211Join_83_85
theorem book3211Join_79_85 : (win reps3 79 6).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=79) (n:=3) (m:=3) book3211Join_79_82 book3211Join_82_85
theorem book3211Join_73_85 : (win reps3 73 12).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=73) (n:=6) (m:=6) book3211Join_73_79 book3211Join_79_85
theorem book3211Join_86_88 : (win reps3 86 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=86) (n:=1) (m:=1) head3211_86Unit head3211_87Unit
theorem book3211Join_85_88 : (win reps3 85 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=85) (n:=1) (m:=2) head3211_85Unit book3211Join_86_88
theorem book3211Join_89_91 : (win reps3 89 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=89) (n:=1) (m:=1) head3211_89Unit head3211_90Unit
theorem book3211Join_88_91 : (win reps3 88 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=88) (n:=1) (m:=2) head3211_88Unit book3211Join_89_91
theorem book3211Join_85_91 : (win reps3 85 6).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=85) (n:=3) (m:=3) book3211Join_85_88 book3211Join_88_91
theorem book3211Join_92_94 : (win reps3 92 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=92) (n:=1) (m:=1) head3211_92Unit head3211_93Unit
theorem book3211Join_91_94 : (win reps3 91 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=91) (n:=1) (m:=2) head3211_91Unit book3211Join_92_94
theorem book3211Join_94_96 : (win reps3 94 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=94) (n:=1) (m:=1) head3211_94Unit head3211_95Unit
theorem book3211Join_96_98 : (win reps3 96 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=96) (n:=1) (m:=1) head3211_96Unit head3211_97Unit
theorem book3211Join_94_98 : (win reps3 94 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=94) (n:=2) (m:=2) book3211Join_94_96 book3211Join_96_98
theorem book3211Join_91_98 : (win reps3 91 7).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=91) (n:=3) (m:=4) book3211Join_91_94 book3211Join_94_98
theorem book3211Join_85_98 : (win reps3 85 13).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=85) (n:=6) (m:=7) book3211Join_85_91 book3211Join_91_98
theorem book3211Join_73_98 : (win reps3 73 25).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=73) (n:=12) (m:=13) book3211Join_73_85 book3211Join_85_98
theorem book3211Join_49_98 : (win reps3 49 49).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=49) (n:=24) (m:=25) book3211Join_49_73 book3211Join_73_98
theorem book3211Join_0_98 : (win reps3 0 98).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=49) (m:=49) book3211Join_0_49 book3211Join_49_98
theorem book3211 : (kit.heads 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  endAll (xs:=reps3) (n:=98) (by decide +kernel) book3211Join_0_98

end EFL13M33Three.QuadNine.OddFour.Tables.Y1

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y1
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_0_0_12 : part kit data 2 2 1 [3, 12] (win p22_0 0 12) 3519793024177319488343736547204975974697938298815 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_0_12_20 : part kit data 2 2 1 [3, 12] (win p22_0 12 8) 19864235960710692403081471351776307107196950207835 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_0Join_0_20 : part kit data 2 2 1 [3, 12] (win p22_0 0 20) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=8) block2221_0_0_12 block2221_0_12_20 (by decide +kernel)
theorem head2221_0 : [[3, 12]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_0) (n:=20) (by decide +kernel) block2221_0Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_0Unit : (win reps2 0 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 0 1 = [[3, 12]] by decide +kernel]
  exact head2221_0
theorem block2221_1_0_14 : part kit data 2 2 1 [3, 24] (win p22_1 0 14) 11230526254461816980297304135014369223199048726197 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_1_14_21 : part kit data 2 2 1 [3, 24] (win p22_1 14 7) 17280352583672272367444630801389383420094167633902 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_1Join_0_21 : part kit data 2 2 1 [3, 24] (win p22_1 0 21) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=14) (m:=7) block2221_1_0_14 block2221_1_14_21 (by decide +kernel)
theorem head2221_1 : [[3, 24]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_1) (n:=21) (by decide +kernel) block2221_1Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_1Unit : (win reps2 1 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 1 1 = [[3, 24]] by decide +kernel]
  exact head2221_1
theorem block2221_2_0_14 : part kit data 2 2 1 [3, 40] (win p22_2 0 14) 16110766379620601941048787103127195226580409090026 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_2_14_20 : part kit data 2 2 1 [3, 40] (win p22_2 14 6) 7274087732845178007058391479213355839901365960189 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_2Join_0_20 : part kit data 2 2 1 [3, 40] (win p22_2 0 20) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=14) (m:=6) block2221_2_0_14 block2221_2_14_20 (by decide +kernel)
theorem head2221_2 : [[3, 40]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_2) (n:=20) (by decide +kernel) block2221_2Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_2Unit : (win reps2 2 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 2 1 = [[3, 40]] by decide +kernel]
  exact head2221_2
theorem block2221_3_0_13 : part kit data 2 2 1 [3, 68] (win p22_3 0 13) 5531989362452476930375192078850706201740159152127 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_3_13_20 : part kit data 2 2 1 [3, 68] (win p22_3 13 7) 20775046382269488190052052947287626468410803049853 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_3Join_0_20 : part kit data 2 2 1 [3, 68] (win p22_3 0 20) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=13) (m:=7) block2221_3_0_13 block2221_3_13_20 (by decide +kernel)
theorem head2221_3 : [[3, 68]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_3) (n:=20) (by decide +kernel) block2221_3Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_3Unit : (win reps2 3 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 3 1 = [[3, 68]] by decide +kernel]
  exact head2221_3
theorem block2221_4_0_14 : part kit data 2 2 1 [3, 80] (win p22_4 0 14) 23292658638795392994402166186259466228327745814527 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_4_14_19 : part kit data 2 2 1 [3, 80] (win p22_4 14 5) 2330635561924019282931680482340053810571546371581 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_4Join_0_19 : part kit data 2 2 1 [3, 80] (win p22_4 0 19) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=14) (m:=5) block2221_4_0_14 block2221_4_14_19 (by decide +kernel)
theorem head2221_4 : [[3, 80]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_4) (n:=19) (by decide +kernel) block2221_4Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_4Unit : (win reps2 4 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 4 1 = [[3, 80]] by decide +kernel]
  exact head2221_4
theorem block2221_5_0_12 : part kit data 2 2 1 [3, 260] (win p22_5 0 12) 9211289915267864310747004697465452393542887303901 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_5_12_21 : part kit data 2 2 1 [3, 260] (win p22_5 12 9) 20019634861179475659272803659637253515189297324023 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_5Join_0_21 : part kit data 2 2 1 [3, 260] (win p22_5 0 21) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=9) block2221_5_0_12 block2221_5_12_21 (by decide +kernel)
theorem head2221_5 : [[3, 260]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_5) (n:=21) (by decide +kernel) block2221_5Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_5Unit : (win reps2 5 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 5 1 = [[3, 260]] by decide +kernel]
  exact head2221_5
theorem block2221_6_0_14 : part kit data 2 2 1 [3, 288] (win p22_6 0 14) 23360956075576339659133802896234867572800860712959 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6_14_21 : part kit data 2 2 1 [3, 288] (win p22_6 14 7) 22768492179528794545521418072820019433191520255357 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6Join_0_21 : part kit data 2 2 1 [3, 288] (win p22_6 0 21) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=14) (m:=7) block2221_6_0_14 block2221_6_14_21 (by decide +kernel)
theorem head2221_6 : [[3, 288]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_6) (n:=21) (by decide +kernel) block2221_6Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_6Unit : (win reps2 6 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 6 1 = [[3, 288]] by decide +kernel]
  exact head2221_6
theorem block2221_7_0_12 : part kit data 2 2 1 [9, 18] (win p22_7 0 12) 18515118174291855308113351156520240633694007587774 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_7_12_21 : part kit data 2 2 1 [9, 18] (win p22_7 12 9) 4868919175443469415053684941402024576402867780729 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_7Join_0_21 : part kit data 2 2 1 [9, 18] (win p22_7 0 21) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=9) block2221_7_0_12 block2221_7_12_21 (by decide +kernel)
theorem head2221_7 : [[9, 18]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_7) (n:=21) (by decide +kernel) block2221_7Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_7Unit : (win reps2 7 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 7 1 = [[9, 18]] by decide +kernel]
  exact head2221_7

end EFL13M33Three.QuadNine.OddFour.Tables.Y1

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y1
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_8_0_13 : part kit data 2 2 1 [9, 48] (win p22_8 0 13) 6462382267259705775049002743619050170078658813307 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_8_13_23 : part kit data 2 2 1 [9, 48] (win p22_8 13 10) 22779871985997302206357326198586857445645584688892 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_8Join_0_23 : part kit data 2 2 1 [9, 48] (win p22_8 0 23) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=13) (m:=10) block2221_8_0_13 block2221_8_13_23 (by decide +kernel)
theorem head2221_8 : [[9, 48]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_8) (n:=23) (by decide +kernel) block2221_8Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_8Unit : (win reps2 8 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 8 1 = [[9, 48]] by decide +kernel]
  exact head2221_8
theorem block2221_9_0_12 : part kit data 2 2 1 [9, 66] (win p22_9 0 12) 15931009730677397790950630488934017413372632333451 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_9_12_24 : part kit data 2 2 1 [9, 66] (win p22_9 12 12) 7455873794513308921992532008504999337243508201340 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_9Join_0_24 : part kit data 2 2 1 [9, 66] (win p22_9 0 24) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=12) block2221_9_0_12 block2221_9_12_24 (by decide +kernel)
theorem head2221_9 : [[9, 66]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_9) (n:=24) (by decide +kernel) block2221_9Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_9Unit : (win reps2 9 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 9 1 = [[9, 66]] by decide +kernel]
  exact head2221_9
theorem block2221_10_0_12 : part kit data 2 2 1 [9, 80] (win p22_10 0 12) 11359255984812792228853387041974447778541613340671 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_10_12_22 : part kit data 2 2 1 [9, 80] (win p22_10 12 10) 21525378283452912978163318154310205659961296154489 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_10Join_0_22 : part kit data 2 2 1 [9, 80] (win p22_10 0 22) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=10) block2221_10_0_12 block2221_10_12_22 (by decide +kernel)
theorem head2221_10 : [[9, 80]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_10) (n:=22) (by decide +kernel) block2221_10Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_10Unit : (win reps2 10 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 10 1 = [[9, 80]] by decide +kernel]
  exact head2221_10
theorem block2221_11_0_12 : part kit data 2 2 1 [9, 130] (win p22_11 0 12) 5101472875045235320645623888172693058720397520764 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_11_12_22 : part kit data 2 2 1 [9, 130] (win p22_11 12 10) 18442499885556181191343207973121312704227981653499 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_11Join_0_22 : part kit data 2 2 1 [9, 130] (win p22_11 0 22) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=10) block2221_11_0_12 block2221_11_12_22 (by decide +kernel)
theorem head2221_11 : [[9, 130]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_11) (n:=22) (by decide +kernel) block2221_11Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_11Unit : (win reps2 11 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 11 1 = [[9, 130]] by decide +kernel]
  exact head2221_11
theorem block2221_12_0_13 : part kit data 2 2 1 [9, 258] (win p22_12 0 13) 9499531248590312237617558694127822503730982353787 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_12_13_21 : part kit data 2 2 1 [9, 258] (win p22_12 13 8) 23019340137274015712087213947108051723388982125804 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_12Join_0_21 : part kit data 2 2 1 [9, 258] (win p22_12 0 21) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=13) (m:=8) block2221_12_0_13 block2221_12_13_21 (by decide +kernel)
theorem head2221_12 : [[9, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_12) (n:=21) (by decide +kernel) block2221_12Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_12Unit : (win reps2 12 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 12 1 = [[9, 258]] by decide +kernel]
  exact head2221_12
theorem block2221_13_0_11 : part kit data 2 2 1 [9, 288] (win p22_13 0 11) 22742258983242780172777698200234162374541062080383 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_13_11_22 : part kit data 2 2 1 [9, 288] (win p22_13 11 11) 6499283735490911388193820154469272606523379416236 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_13Join_0_22 : part kit data 2 2 1 [9, 288] (win p22_13 0 22) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=11) (m:=11) block2221_13_0_11 block2221_13_11_22 (by decide +kernel)
theorem head2221_13 : [[9, 288]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_13) (n:=22) (by decide +kernel) block2221_13Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_13Unit : (win reps2 13 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 13 1 = [[9, 288]] by decide +kernel]
  exact head2221_13
theorem block2221_14_0_13 : part kit data 2 2 1 [10, 20] (win p22_14 0 13) 11640414944659571822734862926021257288854464888242 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_14_13_23 : part kit data 2 2 1 [10, 20] (win p22_14 13 10) 17595064766130154677974680981185308775678449262447 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_14Join_0_23 : part kit data 2 2 1 [10, 20] (win p22_14 0 23) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=13) (m:=10) block2221_14_0_13 block2221_14_13_23 (by decide +kernel)
theorem head2221_14 : [[10, 20]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_14) (n:=23) (by decide +kernel) block2221_14Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_14Unit : (win reps2 14 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 14 1 = [[10, 20]] by decide +kernel]
  exact head2221_14
theorem block2221_15_0_12 : part kit data 2 2 1 [10, 33] (win p22_15 0 12) 23122460706974912811197002522392843204044584370166 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_15_12_21 : part kit data 2 2 1 [10, 33] (win p22_15 12 9) 1735287936402090784404764269637957465126690543935 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_15Join_0_21 : part kit data 2 2 1 [10, 33] (win p22_15 0 21) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=9) block2221_15_0_12 block2221_15_12_21 (by decide +kernel)
theorem head2221_15 : [[10, 33]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_15) (n:=21) (by decide +kernel) block2221_15Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_15Unit : (win reps2 15 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 15 1 = [[10, 33]] by decide +kernel]
  exact head2221_15

end EFL13M33Three.QuadNine.OddFour.Tables.Y1
set_option Elab.async false

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y1
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_16_0_12 : part kit data 2 2 1 [10, 48] (win p22_16 0 12) 1459150774547050374220741076114122215189611015123 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_16_12_21 : part kit data 2 2 1 [10, 48] (win p22_16 12 9) 23112445944248141058672613998450115949900933889406 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_16Join_0_21 : part kit data 2 2 1 [10, 48] (win p22_16 0 21) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=9) block2221_16_0_12 block2221_16_12_21 (by decide +kernel)
theorem head2221_16 : [[10, 48]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_16) (n:=21) (by decide +kernel) block2221_16Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_16Unit : (win reps2 16 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 16 1 = [[10, 48]] by decide +kernel]
  exact head2221_16
theorem block2221_17_0_13 : part kit data 2 2 1 [10, 65] (win p22_17 0 13) 22509087476143894272880260182752387882523007680510 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_17_13_23 : part kit data 2 2 1 [10, 65] (win p22_17 13 10) 7086320680104720658231070381722514678014928481721 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_17Join_0_23 : part kit data 2 2 1 [10, 65] (win p22_17 0 23) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=13) (m:=10) block2221_17_0_13 block2221_17_13_23 (by decide +kernel)
theorem head2221_17 : [[10, 65]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_17) (n:=23) (by decide +kernel) block2221_17Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_17Unit : (win reps2 17 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 17 1 = [[10, 65]] by decide +kernel]
  exact head2221_17
theorem block2221_18_0_11 : part kit data 2 2 1 [10, 68] (win p22_18 0 11) 79445534393855092570244270336381422935499587315 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_18_11_21 : part kit data 2 2 1 [10, 68] (win p22_18 11 10) 23304580837146597265225801365117606370484076662268 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_18Join_0_21 : part kit data 2 2 1 [10, 68] (win p22_18 0 21) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=11) (m:=10) block2221_18_0_11 block2221_18_11_21 (by decide +kernel)
theorem head2221_18 : [[10, 68]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_18) (n:=21) (by decide +kernel) block2221_18Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_18Unit : (win reps2 18 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 18 1 = [[10, 68]] by decide +kernel]
  exact head2221_18
theorem block2221_19_0_13 : part kit data 2 2 1 [10, 80] (win p22_19 0 13) 20700588060538369423384825406735050313711094582655 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_19_13_22 : part kit data 2 2 1 [10, 80] (win p22_19 13 9) 2684196362262968533720135392664078208551419805694 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_19Join_0_22 : part kit data 2 2 1 [10, 80] (win p22_19 0 22) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=13) (m:=9) block2221_19_0_13 block2221_19_13_22 (by decide +kernel)
theorem head2221_19 : [[10, 80]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_19) (n:=22) (by decide +kernel) block2221_19Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_19Unit : (win reps2 19 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 19 1 = [[10, 80]] by decide +kernel]
  exact head2221_19
theorem block2221_20_0_11 : part kit data 2 2 1 [10, 129] (win p22_20 0 11) 16388383860367130446860353608984346796500478258967 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_20_11_21 : part kit data 2 2 1 [10, 129] (win p22_20 11 10) 7010639936533614809090464929593060071880289410554 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_20Join_0_21 : part kit data 2 2 1 [10, 129] (win p22_20 0 21) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=11) (m:=10) block2221_20_0_11 block2221_20_11_21 (by decide +kernel)
theorem head2221_20 : [[10, 129]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_20) (n:=21) (by decide +kernel) block2221_20Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_20Unit : (win reps2 20 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 20 1 = [[10, 129]] by decide +kernel]
  exact head2221_20
theorem block2221_21_0_12 : part kit data 2 2 1 [10, 132] (win p22_21 0 12) 7191739770772659704450938264904496609084310683639 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_21_12_23 : part kit data 2 2 1 [10, 132] (win p22_21 12 11) 17106438573785066747785814801641586251908003126782 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_21Join_0_23 : part kit data 2 2 1 [10, 132] (win p22_21 0 23) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=11) block2221_21_0_12 block2221_21_12_23 (by decide +kernel)
theorem head2221_21 : [[10, 132]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_21) (n:=23) (by decide +kernel) block2221_21Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_21Unit : (win reps2 21 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 21 1 = [[10, 132]] by decide +kernel]
  exact head2221_21
theorem block2221_22_0_12 : part kit data 2 2 1 [10, 257] (win p22_22 0 12) 2105411607840205229573602659728387795040017575575 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_22_12_22 : part kit data 2 2 1 [10, 257] (win p22_22 12 10) 22740300905512258620862448789719133293518834629996 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_22Join_0_22 : part kit data 2 2 1 [10, 257] (win p22_22 0 22) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=10) block2221_22_0_12 block2221_22_12_22 (by decide +kernel)
theorem head2221_22 : [[10, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_22) (n:=22) (by decide +kernel) block2221_22Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_22Unit : (win reps2 22 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 22 1 = [[10, 257]] by decide +kernel]
  exact head2221_22
theorem block2221_23_0_13 : part kit data 2 2 1 [10, 260] (win p22_23 0 13) 20000974299496224957099686534954880826966355587063 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_23_13_21 : part kit data 2 2 1 [10, 260] (win p22_23 13 8) 9977694507016617118323232645454507097034816904634 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_23Join_0_21 : part kit data 2 2 1 [10, 260] (win p22_23 0 21) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=13) (m:=8) block2221_23_0_13 block2221_23_13_21 (by decide +kernel)
theorem head2221_23 : [[10, 260]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_23) (n:=21) (by decide +kernel) block2221_23Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_23Unit : (win reps2 23 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 23 1 = [[10, 260]] by decide +kernel]
  exact head2221_23

end EFL13M33Three.QuadNine.OddFour.Tables.Y1

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y1
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_24_0_12 : part kit data 2 2 1 [10, 288] (win p22_24 0 12) 12762470471584222601508818777350203410455191874867 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_24_12_24 : part kit data 2 2 1 [10, 288] (win p22_24 12 12) 10730032127584037030382490986900599496231197065214 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_24Join_0_24 : part kit data 2 2 1 [10, 288] (win p22_24 0 24) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=12) block2221_24_0_12 block2221_24_12_24 (by decide +kernel)
theorem head2221_24 : [[10, 288]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_24) (n:=24) (by decide +kernel) block2221_24Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_24Unit : (win reps2 24 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 24 1 = [[10, 288]] by decide +kernel]
  exact head2221_24
theorem block2221_25_0_14 : part kit data 2 2 1 [24, 33] (win p22_25 0 14) 23377940531445853537808387521110266600863293239151 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_25_14_19 : part kit data 2 2 1 [24, 33] (win p22_25 14 5) 52560419533861845424020485762996025463155447288 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_25Join_0_19 : part kit data 2 2 1 [24, 33] (win p22_25 0 19) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=14) (m:=5) block2221_25_0_14 block2221_25_14_19 (by decide +kernel)
theorem head2221_25 : [[24, 33]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_25) (n:=19) (by decide +kernel) block2221_25Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_25Unit : (win reps2 25 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 25 1 = [[24, 33]] by decide +kernel]
  exact head2221_25
theorem block2221_26_0_12 : part kit data 2 2 1 [24, 65] (win p22_26 0 12) 23278911275399180728822218023771751614933706208827 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_26_12_19 : part kit data 2 2 1 [24, 65] (win p22_26 12 7) 113767613414802029715051744949781132746792257990 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_26Join_0_19 : part kit data 2 2 1 [24, 65] (win p22_26 0 19) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=7) block2221_26_0_12 block2221_26_12_19 (by decide +kernel)
theorem head2221_26 : [[24, 65]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_26) (n:=19) (by decide +kernel) block2221_26Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_26Unit : (win reps2 26 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 26 1 = [[24, 65]] by decide +kernel]
  exact head2221_26
theorem block2221_27_0_13 : part kit data 2 2 1 [24, 66] (win p22_27 0 13) 18981859081477917258808553777347584177277890194686 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_27_13_22 : part kit data 2 2 1 [24, 66] (win p22_27 13 9) 11344391976694470937388883842504799013435175075789 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_27Join_0_22 : part kit data 2 2 1 [24, 66] (win p22_27 0 22) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=13) (m:=9) block2221_27_0_13 block2221_27_13_22 (by decide +kernel)
theorem head2221_27 : [[24, 66]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_27) (n:=22) (by decide +kernel) block2221_27Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_27Unit : (win reps2 27 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 27 1 = [[24, 66]] by decide +kernel]
  exact head2221_27
theorem block2221_28_0_13 : part kit data 2 2 1 [24, 257] (win p22_28 0 13) 22266471555293372008706286191963975635645419421503 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_28_13_20 : part kit data 2 2 1 [24, 257] (win p22_28 13 7) 5503040875269413427325048172625259169633637623289 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_28Join_0_20 : part kit data 2 2 1 [24, 257] (win p22_28 0 20) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=13) (m:=7) block2221_28_0_13 block2221_28_13_20 (by decide +kernel)
theorem head2221_28 : [[24, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_28) (n:=20) (by decide +kernel) block2221_28Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_28Unit : (win reps2 28 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 28 1 = [[24, 257]] by decide +kernel]
  exact head2221_28
theorem block2221_29_0_13 : part kit data 2 2 1 [24, 258] (win p22_29 0 13) 19667417381957699135622329415145923514162472709503 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_29_13_22 : part kit data 2 2 1 [24, 258] (win p22_29 13 9) 9563953496824839367170313849983872574180641849340 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_29Join_0_22 : part kit data 2 2 1 [24, 258] (win p22_29 0 22) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=13) (m:=9) block2221_29_0_13 block2221_29_13_22 (by decide +kernel)
theorem head2221_29 : [[24, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_29) (n:=22) (by decide +kernel) block2221_29Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_29Unit : (win reps2 29 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 29 1 = [[24, 258]] by decide +kernel]
  exact head2221_29
theorem block2221_30_0_15 : part kit data 2 2 1 [24, 288] (win p22_30 0 15) 22633070851011349814463077619332628774719748568575 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_30_15_22 : part kit data 2 2 1 [24, 288] (win p22_30 15 7) 22676066881514001833920835792004023358228556410750 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_30Join_0_22 : part kit data 2 2 1 [24, 288] (win p22_30 0 22) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=15) (m:=7) block2221_30_0_15 block2221_30_15_22 (by decide +kernel)
theorem head2221_30 : [[24, 288]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_30) (n:=22) (by decide +kernel) block2221_30Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_30Unit : (win reps2 30 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 30 1 = [[24, 288]] by decide +kernel]
  exact head2221_30
theorem block2221_31_0_12 : part kit data 2 2 1 [33, 66] (win p22_31 0 12) 22560208176379876646768908505170105728364230681598 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_31_12_20 : part kit data 2 2 1 [33, 66] (win p22_31 12 8) 6670585626724650311746683106809511587424606223737 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_31Join_0_20 : part kit data 2 2 1 [33, 66] (win p22_31 0 20) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=8) block2221_31_0_12 block2221_31_12_20 (by decide +kernel)
theorem head2221_31 : [[33, 66]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_31) (n:=20) (by decide +kernel) block2221_31Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_31Unit : (win reps2 31 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 31 1 = [[33, 66]] by decide +kernel]
  exact head2221_31

end EFL13M33Three.QuadNine.OddFour.Tables.Y1

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y1
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_32_0_13 : part kit data 2 2 1 [33, 80] (win p22_32 0 13) 22170844814596879373776758283322093729144555683783 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_32_13_23 : part kit data 2 2 1 [33, 80] (win p22_32 13 10) 10000009502096943264575652487740355622180047255036 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_32Join_0_23 : part kit data 2 2 1 [33, 80] (win p22_32 0 23) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=13) (m:=10) block2221_32_0_13 block2221_32_13_23 (by decide +kernel)
theorem head2221_32 : [[33, 80]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_32) (n:=23) (by decide +kernel) block2221_32Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_32Unit : (win reps2 32 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 32 1 = [[33, 80]] by decide +kernel]
  exact head2221_32
theorem block2221_33_0_13 : part kit data 2 2 1 [33, 258] (win p22_33 0 13) 5836658380500518931790306429702872058795240910815 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_33_13_26 : part kit data 2 2 1 [33, 258] (win p22_33 13 13) 22297694153108406058743938640979875358807341137918 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_33Join_0_26 : part kit data 2 2 1 [33, 258] (win p22_33 0 26) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=13) (m:=13) block2221_33_0_13 block2221_33_13_26 (by decide +kernel)
theorem head2221_33 : [[33, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_33) (n:=26) (by decide +kernel) block2221_33Join_0_26) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_33Unit : (win reps2 33 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 33 1 = [[33, 258]] by decide +kernel]
  exact head2221_33
theorem block2221_34_0_13 : part kit data 2 2 1 [40, 65] (win p22_34 0 13) 15837375968796006058445718370636736968316610803551 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_34_13_20 : part kit data 2 2 1 [40, 65] (win p22_34 13 7) 11212089913928735502834385358755567915060563717624 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_34Join_0_20 : part kit data 2 2 1 [40, 65] (win p22_34 0 20) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=13) (m:=7) block2221_34_0_13 block2221_34_13_20 (by decide +kernel)
theorem head2221_34 : [[40, 65]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_34) (n:=20) (by decide +kernel) block2221_34Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_34Unit : (win reps2 34 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 34 1 = [[40, 65]] by decide +kernel]
  exact head2221_34
theorem block2221_35_0_12 : part kit data 2 2 1 [40, 66] (win p22_35 0 12) 23374000704530490215885701045643148429780884385775 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_35_12_22 : part kit data 2 2 1 [40, 66] (win p22_35 12 10) 466842395073752684459982860475327050403048709243 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_35Join_0_22 : part kit data 2 2 1 [40, 66] (win p22_35 0 22) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=10) block2221_35_0_12 block2221_35_12_22 (by decide +kernel)
theorem head2221_35 : [[40, 66]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_35) (n:=22) (by decide +kernel) block2221_35Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_35Unit : (win reps2 35 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 35 1 = [[40, 66]] by decide +kernel]
  exact head2221_35
theorem block2221_36_0_13 : part kit data 2 2 1 [40, 80] (win p22_36 0 13) 1461386544186704712655300364703546228778482486526 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_36_13_22 : part kit data 2 2 1 [40, 80] (win p22_36 13 9) 23179916685333671367520551971731504124062827804653 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_36Join_0_22 : part kit data 2 2 1 [40, 80] (win p22_36 0 22) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=13) (m:=9) block2221_36_0_13 block2221_36_13_22 (by decide +kernel)
theorem head2221_36 : [[40, 80]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_36) (n:=22) (by decide +kernel) block2221_36Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_36Unit : (win reps2 36 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 36 1 = [[40, 80]] by decide +kernel]
  exact head2221_36
theorem block2221_37_0_13 : part kit data 2 2 1 [40, 129] (win p22_37 0 13) 22926587240268795535490821444794700642619321374191 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_37_13_21 : part kit data 2 2 1 [40, 129] (win p22_37 13 8) 7100485467064624550749972746780134727855011266524 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_37Join_0_21 : part kit data 2 2 1 [40, 129] (win p22_37 0 21) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=13) (m:=8) block2221_37_0_13 block2221_37_13_21 (by decide +kernel)
theorem head2221_37 : [[40, 129]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_37) (n:=21) (by decide +kernel) block2221_37Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_37Unit : (win reps2 37 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 37 1 = [[40, 129]] by decide +kernel]
  exact head2221_37
theorem block2221_38_0_13 : part kit data 2 2 1 [40, 130] (win p22_38 0 13) 10315768825024867477282305905990055305104259540841 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_38_13_21 : part kit data 2 2 1 [40, 130] (win p22_38 13 8) 18997066588857280331785298205316945046645137997270 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_38Join_0_21 : part kit data 2 2 1 [40, 130] (win p22_38 0 21) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=13) (m:=8) block2221_38_0_13 block2221_38_13_21 (by decide +kernel)
theorem head2221_38 : [[40, 130]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_38) (n:=21) (by decide +kernel) block2221_38Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_38Unit : (win reps2 38 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 38 1 = [[40, 130]] by decide +kernel]
  exact head2221_38
theorem block2221_39_0_12 : part kit data 2 2 1 [40, 257] (win p22_39 0 12) 10445907643599388291468710622857167513880032770527 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_39_12_23 : part kit data 2 2 1 [40, 257] (win p22_39 12 11) 14586411254802598424612174392738687551672006207486 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_39Join_0_23 : part kit data 2 2 1 [40, 257] (win p22_39 0 23) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=11) block2221_39_0_12 block2221_39_12_23 (by decide +kernel)
theorem head2221_39 : [[40, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_39) (n:=23) (by decide +kernel) block2221_39Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_39Unit : (win reps2 39 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 39 1 = [[40, 257]] by decide +kernel]
  exact head2221_39

end EFL13M33Three.QuadNine.OddFour.Tables.Y1

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y1
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_40_0_14 : part kit data 2 2 1 [40, 258] (win p22_40 0 14) 7945381359817094493807969507278865119082452549116 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_40_14_22 : part kit data 2 2 1 [40, 258] (win p22_40 14 8) 21664837290140509362391006974698267307617960314459 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_40Join_0_22 : part kit data 2 2 1 [40, 258] (win p22_40 0 22) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=14) (m:=8) block2221_40_0_14 block2221_40_14_22 (by decide +kernel)
theorem head2221_40 : [[40, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_40) (n:=22) (by decide +kernel) block2221_40Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_40Unit : (win reps2 40 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 40 1 = [[40, 258]] by decide +kernel]
  exact head2221_40
theorem block2221_41_0_13 : part kit data 2 2 1 [65, 130] (win p22_41 0 13) 7390304493933128335928887582560278479583401861949 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_41_13_24 : part kit data 2 2 1 [65, 130] (win p22_41 13 11) 16050814400919779231392661685209748623148146744787 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_41Join_0_24 : part kit data 2 2 1 [65, 130] (win p22_41 0 24) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=13) (m:=11) block2221_41_0_13 block2221_41_13_24 (by decide +kernel)
theorem head2221_41 : [[65, 130]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_41) (n:=24) (by decide +kernel) block2221_41Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_41Unit : (win reps2 41 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 41 1 = [[65, 130]] by decide +kernel]
  exact head2221_41
theorem block2221_42_0_13 : part kit data 2 2 1 [65, 136] (win p22_42 0 13) 10641311304971835784304533112806016714435383261182 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_42_13_23 : part kit data 2 2 1 [65, 136] (win p22_42 13 10) 17507670518936892585364212456077821864954291011027 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_42Join_0_23 : part kit data 2 2 1 [65, 136] (win p22_42 0 23) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=13) (m:=10) block2221_42_0_13 block2221_42_13_23 (by decide +kernel)
theorem head2221_42 : [[65, 136]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_42) (n:=23) (by decide +kernel) block2221_42Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_42Unit : (win reps2 42 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 42 1 = [[65, 136]] by decide +kernel]
  exact head2221_42
theorem block2221_43_0_13 : part kit data 2 2 1 [65, 258] (win p22_43 0 13) 9851904387117179303370387322406310289974713253182 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_43_13_21 : part kit data 2 2 1 [65, 258] (win p22_43 13 8) 22304078817376936501733924980329140446649404035069 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_43Join_0_21 : part kit data 2 2 1 [65, 258] (win p22_43 0 21) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=13) (m:=8) block2221_43_0_13 block2221_43_13_21 (by decide +kernel)
theorem head2221_43 : [[65, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_43) (n:=21) (by decide +kernel) block2221_43Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_43Unit : (win reps2 43 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 43 1 = [[65, 258]] by decide +kernel]
  exact head2221_43
theorem block2221_44_0_13 : part kit data 2 2 1 [65, 288] (win p22_44 0 13) 4332220041692044127804984782861042770921115746251 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_44_13_22 : part kit data 2 2 1 [65, 288] (win p22_44 13 9) 22717429910226314220723609164112947532551516318973 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_44Join_0_22 : part kit data 2 2 1 [65, 288] (win p22_44 0 22) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=13) (m:=9) block2221_44_0_13 block2221_44_13_22 (by decide +kernel)
theorem head2221_44 : [[65, 288]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_44) (n:=22) (by decide +kernel) block2221_44Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_44Unit : (win reps2 44 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 44 1 = [[65, 288]] by decide +kernel]
  exact head2221_44
theorem block2221_45_0_11 : part kit data 2 2 1 [66, 132] (win p22_45 0 11) 17042275954536127190822619481292715314110440519389 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_45_11_23 : part kit data 2 2 1 [66, 132] (win p22_45 11 12) 7255902482494619916593249895103887172788250734074 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_45Join_0_23 : part kit data 2 2 1 [66, 132] (win p22_45 0 23) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=11) (m:=12) block2221_45_0_11 block2221_45_11_23 (by decide +kernel)
theorem head2221_45 : [[66, 132]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_45) (n:=23) (by decide +kernel) block2221_45Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_45Unit : (win reps2 45 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 45 1 = [[66, 132]] by decide +kernel]
  exact head2221_45
theorem block2221_46_0_14 : part kit data 2 2 1 [66, 136] (win p22_46 0 14) 22541915119679221625093556527985581381704212018170 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_46_14_23 : part kit data 2 2 1 [66, 136] (win p22_46 14 9) 2669434847311116091119588349606872561724335029711 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_46Join_0_23 : part kit data 2 2 1 [66, 136] (win p22_46 0 23) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=14) (m:=9) block2221_46_0_14 block2221_46_14_23 (by decide +kernel)
theorem head2221_46 : [[66, 136]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_46) (n:=23) (by decide +kernel) block2221_46Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_46Unit : (win reps2 46 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 46 1 = [[66, 136]] by decide +kernel]
  exact head2221_46
theorem block2221_47_0_11 : part kit data 2 2 1 [66, 257] (win p22_47 0 11) 9322770853201794677370481266102275664505340951369 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_47_11_24 : part kit data 2 2 1 [66, 257] (win p22_47 11 13) 17166946347921151194226105415074592130919338700222 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_47Join_0_24 : part kit data 2 2 1 [66, 257] (win p22_47 0 24) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=11) (m:=13) block2221_47_0_11 block2221_47_11_24 (by decide +kernel)
theorem head2221_47 : [[66, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_47) (n:=24) (by decide +kernel) block2221_47Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_47Unit : (win reps2 47 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 47 1 = [[66, 257]] by decide +kernel]
  exact head2221_47

end EFL13M33Three.QuadNine.OddFour.Tables.Y1

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y1
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_48_0_12 : part kit data 2 2 1 [66, 260] (win p22_48 0 12) 9017210926095963111989369969991731515184201595871 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_48_12_20 : part kit data 2 2 1 [66, 260] (win p22_48 12 8) 20264202795340848028427124661410390771525170877800 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_48Join_0_20 : part kit data 2 2 1 [66, 260] (win p22_48 0 20) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=8) block2221_48_0_12 block2221_48_12_20 (by decide +kernel)
theorem head2221_48 : [[66, 260]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_48) (n:=20) (by decide +kernel) block2221_48Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_48Unit : (win reps2 48 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 48 1 = [[66, 260]] by decide +kernel]
  exact head2221_48
theorem block2221_49_0_13 : part kit data 2 2 1 [66, 288] (win p22_49 0 13) 20391779456676039871971204191554008056020298612607 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_49_13_23 : part kit data 2 2 1 [66, 288] (win p22_49 13 10) 9569093410270171250209454875631939487615853489391 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_49Join_0_23 : part kit data 2 2 1 [66, 288] (win p22_49 0 23) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=13) (m:=10) block2221_49_0_13 block2221_49_13_23 (by decide +kernel)
theorem head2221_49 : [[66, 288]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_49) (n:=23) (by decide +kernel) block2221_49Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_49Unit : (win reps2 49 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 49 1 = [[66, 288]] by decide +kernel]
  exact head2221_49
theorem block2221_50_0_13 : part kit data 2 2 1 [80, 136] (win p22_50 0 13) 20353949055777035952653698559820141009657669810686 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_50_13_20 : part kit data 2 2 1 [80, 136] (win p22_50 13 7) 20569434834221426870360791939093901429904979777405 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_50Join_0_20 : part kit data 2 2 1 [80, 136] (win p22_50 0 20) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=13) (m:=7) block2221_50_0_13 block2221_50_13_20 (by decide +kernel)
theorem head2221_50 : [[80, 136]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_50) (n:=20) (by decide +kernel) block2221_50Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_50Unit : (win reps2 50 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 50 1 = [[80, 136]] by decide +kernel]
  exact head2221_50
theorem block2221_51_0_14 : part kit data 2 2 1 [80, 257] (win p22_51 0 14) 22333556235653628470588375898768614106405560057822 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_51_14_22 : part kit data 2 2 1 [80, 257] (win p22_51 14 8) 8359031858505963748807500952179520910569927343999 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_51Join_0_22 : part kit data 2 2 1 [80, 257] (win p22_51 0 22) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=14) (m:=8) block2221_51_0_14 block2221_51_14_22 (by decide +kernel)
theorem head2221_51 : [[80, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_51) (n:=22) (by decide +kernel) block2221_51Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_51Unit : (win reps2 51 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 51 1 = [[80, 257]] by decide +kernel]
  exact head2221_51
theorem block2221_52_0_12 : part kit data 2 2 1 [80, 258] (win p22_52 0 12) 6472500033179737175212749028355622187160337080826 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_52_12_22 : part kit data 2 2 1 [80, 258] (win p22_52 12 10) 17280221597242638826576966121833021421724564971519 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_52Join_0_22 : part kit data 2 2 1 [80, 258] (win p22_52 0 22) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=10) block2221_52_0_12 block2221_52_12_22 (by decide +kernel)
theorem head2221_52 : [[80, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_52) (n:=22) (by decide +kernel) block2221_52Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_52Unit : (win reps2 52 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 52 1 = [[80, 258]] by decide +kernel]
  exact head2221_52
theorem block2221_53_0_13 : part kit data 2 2 1 [80, 288] (win p22_53 0 13) 18634127149554482978716955105841140756754716426237 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_53_13_25 : part kit data 2 2 1 [80, 288] (win p22_53 13 12) 11440278712518220284393613808792721693348499027307 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_53Join_0_25 : part kit data 2 2 1 [80, 288] (win p22_53 0 25) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=13) (m:=12) block2221_53_0_13 block2221_53_13_25 (by decide +kernel)
theorem head2221_53 : [[80, 288]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_53) (n:=25) (by decide +kernel) block2221_53Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_53Unit : (win reps2 53 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 53 1 = [[80, 288]] by decide +kernel]
  exact head2221_53

end EFL13M33Three.QuadNine.OddFour.Tables.Y1

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y1
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book2221Join_1_3 : (win reps2 1 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head2221_1Unit head2221_2Unit
theorem book2221Join_0_3 : (win reps2 0 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head2221_0Unit book2221Join_1_3
theorem book2221Join_4_6 : (win reps2 4 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=4) (n:=1) (m:=1) head2221_4Unit head2221_5Unit
theorem book2221Join_3_6 : (win reps2 3 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=3) (n:=1) (m:=2) head2221_3Unit book2221Join_4_6
theorem book2221Join_0_6 : (win reps2 0 6).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=3) (m:=3) book2221Join_0_3 book2221Join_3_6
theorem book2221Join_7_9 : (win reps2 7 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=7) (n:=1) (m:=1) head2221_7Unit head2221_8Unit
theorem book2221Join_6_9 : (win reps2 6 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=6) (n:=1) (m:=2) head2221_6Unit book2221Join_7_9
theorem book2221Join_9_11 : (win reps2 9 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=9) (n:=1) (m:=1) head2221_9Unit head2221_10Unit
theorem book2221Join_11_13 : (win reps2 11 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=11) (n:=1) (m:=1) head2221_11Unit head2221_12Unit
theorem book2221Join_9_13 : (win reps2 9 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=9) (n:=2) (m:=2) book2221Join_9_11 book2221Join_11_13
theorem book2221Join_6_13 : (win reps2 6 7).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=6) (n:=3) (m:=4) book2221Join_6_9 book2221Join_9_13
theorem book2221Join_0_13 : (win reps2 0 13).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=6) (m:=7) book2221Join_0_6 book2221Join_6_13
theorem book2221Join_14_16 : (win reps2 14 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=14) (n:=1) (m:=1) head2221_14Unit head2221_15Unit
theorem book2221Join_13_16 : (win reps2 13 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=13) (n:=1) (m:=2) head2221_13Unit book2221Join_14_16
theorem book2221Join_16_18 : (win reps2 16 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=16) (n:=1) (m:=1) head2221_16Unit head2221_17Unit
theorem book2221Join_18_20 : (win reps2 18 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=18) (n:=1) (m:=1) head2221_18Unit head2221_19Unit
theorem book2221Join_16_20 : (win reps2 16 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=16) (n:=2) (m:=2) book2221Join_16_18 book2221Join_18_20
theorem book2221Join_13_20 : (win reps2 13 7).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=13) (n:=3) (m:=4) book2221Join_13_16 book2221Join_16_20
theorem book2221Join_21_23 : (win reps2 21 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=21) (n:=1) (m:=1) head2221_21Unit head2221_22Unit
theorem book2221Join_20_23 : (win reps2 20 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=20) (n:=1) (m:=2) head2221_20Unit book2221Join_21_23
theorem book2221Join_23_25 : (win reps2 23 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=23) (n:=1) (m:=1) head2221_23Unit head2221_24Unit
theorem book2221Join_25_27 : (win reps2 25 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=25) (n:=1) (m:=1) head2221_25Unit head2221_26Unit
theorem book2221Join_23_27 : (win reps2 23 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=23) (n:=2) (m:=2) book2221Join_23_25 book2221Join_25_27
theorem book2221Join_20_27 : (win reps2 20 7).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=20) (n:=3) (m:=4) book2221Join_20_23 book2221Join_23_27
theorem book2221Join_13_27 : (win reps2 13 14).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=13) (n:=7) (m:=7) book2221Join_13_20 book2221Join_20_27
theorem book2221Join_0_27 : (win reps2 0 27).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=13) (m:=14) book2221Join_0_13 book2221Join_13_27
theorem book2221Join_28_30 : (win reps2 28 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=28) (n:=1) (m:=1) head2221_28Unit head2221_29Unit
theorem book2221Join_27_30 : (win reps2 27 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=27) (n:=1) (m:=2) head2221_27Unit book2221Join_28_30
theorem book2221Join_31_33 : (win reps2 31 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=31) (n:=1) (m:=1) head2221_31Unit head2221_32Unit
theorem book2221Join_30_33 : (win reps2 30 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=30) (n:=1) (m:=2) head2221_30Unit book2221Join_31_33
theorem book2221Join_27_33 : (win reps2 27 6).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=27) (n:=3) (m:=3) book2221Join_27_30 book2221Join_30_33
theorem book2221Join_34_36 : (win reps2 34 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=34) (n:=1) (m:=1) head2221_34Unit head2221_35Unit
theorem book2221Join_33_36 : (win reps2 33 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=33) (n:=1) (m:=2) head2221_33Unit book2221Join_34_36
theorem book2221Join_36_38 : (win reps2 36 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=36) (n:=1) (m:=1) head2221_36Unit head2221_37Unit
theorem book2221Join_38_40 : (win reps2 38 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=38) (n:=1) (m:=1) head2221_38Unit head2221_39Unit
theorem book2221Join_36_40 : (win reps2 36 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=36) (n:=2) (m:=2) book2221Join_36_38 book2221Join_38_40
theorem book2221Join_33_40 : (win reps2 33 7).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=33) (n:=3) (m:=4) book2221Join_33_36 book2221Join_36_40
theorem book2221Join_27_40 : (win reps2 27 13).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=27) (n:=6) (m:=7) book2221Join_27_33 book2221Join_33_40
theorem book2221Join_41_43 : (win reps2 41 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=41) (n:=1) (m:=1) head2221_41Unit head2221_42Unit
theorem book2221Join_40_43 : (win reps2 40 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=40) (n:=1) (m:=2) head2221_40Unit book2221Join_41_43
theorem book2221Join_43_45 : (win reps2 43 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=43) (n:=1) (m:=1) head2221_43Unit head2221_44Unit
theorem book2221Join_45_47 : (win reps2 45 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=45) (n:=1) (m:=1) head2221_45Unit head2221_46Unit
theorem book2221Join_43_47 : (win reps2 43 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=43) (n:=2) (m:=2) book2221Join_43_45 book2221Join_45_47
theorem book2221Join_40_47 : (win reps2 40 7).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=40) (n:=3) (m:=4) book2221Join_40_43 book2221Join_43_47
theorem book2221Join_48_50 : (win reps2 48 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=48) (n:=1) (m:=1) head2221_48Unit head2221_49Unit
theorem book2221Join_47_50 : (win reps2 47 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=47) (n:=1) (m:=2) head2221_47Unit book2221Join_48_50
theorem book2221Join_50_52 : (win reps2 50 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=50) (n:=1) (m:=1) head2221_50Unit head2221_51Unit
theorem book2221Join_52_54 : (win reps2 52 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=52) (n:=1) (m:=1) head2221_52Unit head2221_53Unit
theorem book2221Join_50_54 : (win reps2 50 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=50) (n:=2) (m:=2) book2221Join_50_52 book2221Join_52_54
theorem book2221Join_47_54 : (win reps2 47 7).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=47) (n:=3) (m:=4) book2221Join_47_50 book2221Join_50_54
theorem book2221Join_40_54 : (win reps2 40 14).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=40) (n:=7) (m:=7) book2221Join_40_47 book2221Join_47_54
theorem book2221Join_27_54 : (win reps2 27 27).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=27) (n:=13) (m:=14) book2221Join_27_40 book2221Join_40_54
theorem book2221Join_0_54 : (win reps2 0 54).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=27) (m:=27) book2221Join_0_27 book2221Join_27_54
theorem book2221 : (kit.heads 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  endAll (xs:=reps2) (n:=54) (by decide +kernel) book2221Join_0_54

end EFL13M33Three.QuadNine.OddFour.Tables.Y1

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y1
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem allBook : Book kit data bundle :=
  dispatch kit data bundle book4300 book4210 book4111 book3310 book3220 book3211 book2221
theorem allPending : kit.Pending bundle := pending kit data bundle allFacts allBook

end EFL13M33Three.QuadNine.OddFour.Tables.Y1
namespace EFL13M33Three.QuadNine.OddFour.Tables.Y1
open OddThree.OrbitRows
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem cellInput : OddFour.CellsOK kit := OddFour.Cells.Y1.asCells (K:=kit) (by decide +kernel)
theorem assembled : ∃ K : Slim.Kit roots, OddFour.CellsOK K ∧ K.Checked := by
  refine ⟨kit,cellInput,?_⟩
  intro a b c d hs q hq
  exact ⟨kit.lookup bundle a b q, allPending a b c d hs q hq⟩
end EFL13M33Three.QuadNine.OddFour.Tables.Y1
