module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY1G3
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY1
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_20_0_14 : part kit data 2 2 1 [20, 65] (win p22_20 0 14) 638029274766725173294762317510644174779 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_20_14_21 : part kit data 2 2 1 [20, 65] (win p22_20 14 7) 59150902899639264397634837882258030541 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_20Join_0_21 : part kit data 2 2 1 [20, 65] (win p22_20 0 21) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=14) (m:=7) block2221_20_0_14 block2221_20_14_21 (by decide +kernel)
theorem head2221_20 : [[20, 65]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_20) (n:=21) (by decide +kernel) block2221_20Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_20Unit : (win reps2 20 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 20 1 = [[20, 65]] by decide +kernel]
  exact head2221_20
theorem block2221_21_0_15 : part kit data 2 2 1 [20, 72] (win p22_21 0 15) 489155740184620130718152044444152496127 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_21_15_19 : part kit data 2 2 1 [20, 72] (win p22_21 15 4) 191417147205724594534155966362381472062 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_21Join_0_19 : part kit data 2 2 1 [20, 72] (win p22_21 0 19) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=15) (m:=4) block2221_21_0_15 block2221_21_15_19 (by decide +kernel)
theorem head2221_21 : [[20, 72]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_21) (n:=19) (by decide +kernel) block2221_21Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_21Unit : (win reps2 21 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 21 1 = [[20, 72]] by decide +kernel]
  exact head2221_21
theorem block2221_22_0_15 : part kit data 2 2 1 [20, 96] (win p22_22 0 15) 679567650345601043186767733563984968671 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_22_15_19 : part kit data 2 2 1 [20, 96] (win p22_22 15 4) 2339941271663233358141311087605269728 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_22Join_0_19 : part kit data 2 2 1 [20, 96] (win p22_22 0 19) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=15) (m:=4) block2221_22_0_15 block2221_22_15_19 (by decide +kernel)
theorem head2221_22 : [[20, 96]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_22) (n:=19) (by decide +kernel) block2221_22Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_22Unit : (win reps2 22 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 22 1 = [[20, 96]] by decide +kernel]
  exact head2221_22
theorem block2221_23_0_14 : part kit data 2 2 1 [20, 129] (win p22_23 0 14) 487826509626913400418602170963730608125 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_23_14_22 : part kit data 2 2 1 [20, 129] (win p22_23 14 8) 193361712458577236533600309891009934466 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_23Join_0_22 : part kit data 2 2 1 [20, 129] (win p22_23 0 22) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=14) (m:=8) block2221_23_0_14 block2221_23_14_22 (by decide +kernel)
theorem head2221_23 : [[20, 129]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_23) (n:=22) (by decide +kernel) block2221_23Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_23Unit : (win reps2 23 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 23 1 = [[20, 129]] by decide +kernel]
  exact head2221_23
theorem block2221_24_0_14 : part kit data 2 2 1 [20, 136] (win p22_24 0 14) 656617695889925508724845758387264155643 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_24_14_23 : part kit data 2 2 1 [20, 136] (win p22_24 14 9) 206230085506623143794400553476921857886 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_24Join_0_23 : part kit data 2 2 1 [20, 136] (win p22_24 0 23) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=14) (m:=9) block2221_24_0_14 block2221_24_14_23 (by decide +kernel)
theorem head2221_24 : [[20, 136]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_24) (n:=23) (by decide +kernel) block2221_24Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_24Unit : (win reps2 24 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 24 1 = [[20, 136]] by decide +kernel]
  exact head2221_24

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY1

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY1
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_25_0_15 : part kit data 2 2 1 [20, 257] (win p22_25 0 15) 659047368880718589832714283597315424223 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_25_15_21 : part kit data 2 2 1 [20, 257] (win p22_25 15 6) 369116448971710662259028122348458099647 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_25Join_0_21 : part kit data 2 2 1 [20, 257] (win p22_25 0 21) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=15) (m:=6) block2221_25_0_15 block2221_25_15_21 (by decide +kernel)
theorem head2221_25 : [[20, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_25) (n:=21) (by decide +kernel) block2221_25Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_25Unit : (win reps2 25 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 25 1 = [[20, 257]] by decide +kernel]
  exact head2221_25
theorem block2221_26_0_14 : part kit data 2 2 1 [20, 264] (win p22_26 0 14) 653708876147920128608776069530567831551 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_26_14_23 : part kit data 2 2 1 [20, 264] (win p22_26 14 9) 412384630914178200478215628892576423799 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_26Join_0_23 : part kit data 2 2 1 [20, 264] (win p22_26 0 23) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=14) (m:=9) block2221_26_0_14 block2221_26_14_23 (by decide +kernel)
theorem head2221_26 : [[20, 264]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_26) (n:=23) (by decide +kernel) block2221_26Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_26Unit : (win reps2 26 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 26 1 = [[20, 264]] by decide +kernel]
  exact head2221_26
theorem block2221_27_0_14 : part kit data 2 2 1 [65, 130] (win p22_27 0 14) 659108682605890610623007837880045140991 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_27_14_24 : part kit data 2 2 1 [65, 130] (win p22_27 14 10) 36125060668930607586209815706651529003 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_27Join_0_24 : part kit data 2 2 1 [65, 130] (win p22_27 0 24) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=14) (m:=10) block2221_27_0_14 block2221_27_14_24 (by decide +kernel)
theorem head2221_27 : [[65, 130]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_27) (n:=24) (by decide +kernel) block2221_27Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_27Unit : (win reps2 27 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 27 1 = [[65, 130]] by decide +kernel]
  exact head2221_27
theorem block2221_28_0_14 : part kit data 2 2 1 [65, 136] (win p22_28 0 14) 616714895211102448406206339071455625211 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_28_14_23 : part kit data 2 2 1 [65, 136] (win p22_28 14 9) 593735418279945638217048101498590837261 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_28Join_0_23 : part kit data 2 2 1 [65, 136] (win p22_28 0 23) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=14) (m:=9) block2221_28_0_14 block2221_28_14_23 (by decide +kernel)
theorem head2221_28 : [[65, 136]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_28) (n:=23) (by decide +kernel) block2221_28Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_28Unit : (win reps2 28 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 28 1 = [[65, 136]] by decide +kernel]
  exact head2221_28
theorem block2221_29_0_14 : part kit data 2 2 1 [65, 144] (win p22_29 0 14) 659276093140004577932319132547412918137 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_29_14_23 : part kit data 2 2 1 [65, 144] (win p22_29 14 9) 81106508849498335141289430328845279742 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_29Join_0_23 : part kit data 2 2 1 [65, 144] (win p22_29 0 23) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=14) (m:=9) block2221_29_0_14 block2221_29_14_23 (by decide +kernel)
theorem head2221_29 : [[65, 144]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_29) (n:=23) (by decide +kernel) block2221_29Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_29Unit : (win reps2 29 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 29 1 = [[65, 144]] by decide +kernel]
  exact head2221_29

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY1
