module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY10G3
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY10G15
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY10G6
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY10G9
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY10G12
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePalette
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCellsY10End
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY10
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_16_0_14 : part kit data 2 2 1 [12, 48] (win p22_16 0 14) 1992928017574661979738525725826677245 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_16_14_24 : part kit data 2 2 1 [12, 48] (win p22_16 14 10) 884908185689556253139388937341568682 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_16Join_0_24 : part kit data 2 2 1 [12, 48] (win p22_16 0 24) 2658455991569831745807614120560689151 = true :=
  splitPart (i:=0) (n:=14) (m:=10) block2221_16_0_14 block2221_16_14_24 (by decide +kernel)
theorem head2221_16 : [[12, 48]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_16) (n:=24) (by decide +kernel) block2221_16Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_16Unit : (win reps2 16 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 16 1 = [[12, 48]] by decide +kernel]
  exact head2221_16
theorem block2221_17_0_15 : part kit data 2 2 1 [12, 65] (win p22_17 0 15) 2657157600355505285901360877267318143 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_17_15_20 : part kit data 2 2 1 [12, 65] (win p22_17 15 5) 717835379356158936466268915685558912 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_17Join_0_20 : part kit data 2 2 1 [12, 65] (win p22_17 0 20) 2658455991569831745807614120560689151 = true :=
  splitPart (i:=0) (n:=15) (m:=5) block2221_17_0_15 block2221_17_15_20 (by decide +kernel)
theorem head2221_17 : [[12, 65]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_17) (n:=20) (by decide +kernel) block2221_17Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_17Unit : (win reps2 17 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 17 1 = [[12, 65]] by decide +kernel]
  exact head2221_17
theorem block2221_18_0_15 : part kit data 2 2 1 [12, 144] (win p22_18 0 15) 2658455991550488923468156126768315391 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_18_15_19 : part kit data 2 2 1 [12, 144] (win p22_18 15 4) 5234195311631662152981954248918105 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_18Join_0_19 : part kit data 2 2 1 [12, 144] (win p22_18 0 19) 2658455991569831745807614120560689151 = true :=
  splitPart (i:=0) (n:=15) (m:=4) block2221_18_0_15 block2221_18_15_19 (by decide +kernel)
theorem head2221_18 : [[12, 144]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_18) (n:=19) (by decide +kernel) block2221_18Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_18Unit : (win reps2 18 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 18 1 = [[12, 144]] by decide +kernel]
  exact head2221_18
theorem block2221_19_0_15 : part kit data 2 2 1 [12, 257] (win p22_19 0 15) 2658455991569831727216750374825213934 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_19_15_19 : part kit data 2 2 1 [12, 257] (win p22_19 15 4) 41544752754793578281250500261330973 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_19Join_0_19 : part kit data 2 2 1 [12, 257] (win p22_19 0 19) 2658455991569831745807614120560689151 = true :=
  splitPart (i:=0) (n:=15) (m:=4) block2221_19_0_15 block2221_19_15_19 (by decide +kernel)
theorem head2221_19 : [[12, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_19) (n:=19) (by decide +kernel) block2221_19Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_19Unit : (win reps2 19 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 19 1 = [[12, 257]] by decide +kernel]
  exact head2221_19
theorem block2221_20_0_16 : part kit data 2 2 1 [24, 33] (win p22_20 0 16) 2653263694711296918156565623947127799 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_20_16_20 : part kit data 2 2 1 [24, 33] (win p22_20 16 4) 6490376228752236718391698622789194 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_20Join_0_20 : part kit data 2 2 1 [24, 33] (win p22_20 0 20) 2658455991569831745807614120560689151 = true :=
  splitPart (i:=0) (n:=16) (m:=4) block2221_20_0_16 block2221_20_16_20 (by decide +kernel)
theorem head2221_20 : [[24, 33]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_20) (n:=20) (by decide +kernel) block2221_20Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_20Unit : (win reps2 20 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 20 1 = [[24, 33]] by decide +kernel]
  exact head2221_20
theorem block2221_21_0_15 : part kit data 2 2 1 [24, 36] (win p22_21 0 15) 2658455991569809904502342878261934079 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_21_15_18 : part kit data 2 2 1 [24, 36] (win p22_21 15 3) 10384755925964788926661693712369712 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_21Join_0_18 : part kit data 2 2 1 [24, 36] (win p22_21 0 18) 2658455991569831745807614120560689151 = true :=
  splitPart (i:=0) (n:=15) (m:=3) block2221_21_0_15 block2221_21_15_18 (by decide +kernel)
theorem head2221_21 : [[24, 36]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_21) (n:=18) (by decide +kernel) block2221_21Join_0_18) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_21Unit : (win reps2 21 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 21 1 = [[24, 36]] by decide +kernel]
  exact head2221_21
theorem block2221_22_0_16 : part kit data 2 2 1 [24, 257] (win p22_22 0 16) 2657157600442547907911758164411809791 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_22_16_19 : part kit data 2 2 1 [24, 257] (win p22_22 16 3) 204447208352888103309376062641668224 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_22Join_0_19 : part kit data 2 2 1 [24, 257] (win p22_22 0 19) 2658455991569831745807614120560689151 = true :=
  splitPart (i:=0) (n:=16) (m:=3) block2221_22_0_16 block2221_22_16_19 (by decide +kernel)
theorem head2221_22 : [[24, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_22) (n:=19) (by decide +kernel) block2221_22Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_22Unit : (win reps2 22 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 22 1 = [[24, 257]] by decide +kernel]
  exact head2221_22
theorem block2221_23_0_15 : part kit data 2 2 1 [33, 66] (win p22_23 0 15) 2637686802859066695558865669828080637 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_23_15_20 : part kit data 2 2 1 [33, 66] (win p22_23 15 5) 2016355808891552047377437873936632962 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_23Join_0_20 : part kit data 2 2 1 [33, 66] (win p22_23 0 20) 2658455991569831745807614120560689151 = true :=
  splitPart (i:=0) (n:=15) (m:=5) block2221_23_0_15 block2221_23_15_20 (by decide +kernel)
theorem head2221_23 : [[33, 66]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_23) (n:=20) (by decide +kernel) block2221_23Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_23Unit : (win reps2 23 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 23 1 = [[33, 66]] by decide +kernel]
  exact head2221_23

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY10

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY10
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_24_0_15 : part kit data 2 2 1 [33, 68] (win p22_24 0 15) 2658455991569831672019226048472285183 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_24_15_19 : part kit data 2 2 1 [33, 68] (win p22_24 15 4) 432593414126475439603917886399184896 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_24Join_0_19 : part kit data 2 2 1 [33, 68] (win p22_24 0 19) 2658455991569831745807614120560689151 = true :=
  splitPart (i:=0) (n:=15) (m:=4) block2221_24_0_15 block2221_24_15_19 (by decide +kernel)
theorem head2221_24 : [[33, 68]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_24) (n:=19) (by decide +kernel) block2221_24Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_24Unit : (win reps2 24 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 24 1 = [[33, 68]] by decide +kernel]
  exact head2221_24
theorem block2221_25_0_15 : part kit data 2 2 1 [33, 72] (win p22_25 0 15) 2658445790943907942036764868474829823 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_25_15_21 : part kit data 2 2 1 [33, 72] (win p22_25 15 6) 1433124698436416288997827243432823808 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_25Join_0_21 : part kit data 2 2 1 [33, 72] (win p22_25 0 21) 2658455991569831745807614120560689151 = true :=
  splitPart (i:=0) (n:=15) (m:=6) block2221_25_0_15 block2221_25_15_21 (by decide +kernel)
theorem head2221_25 : [[33, 72]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_25) (n:=21) (by decide +kernel) block2221_25Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_25Unit : (win reps2 25 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 25 1 = [[33, 72]] by decide +kernel]
  exact head2221_25
theorem block2221_26_0_16 : part kit data 2 2 1 [33, 136] (win p22_26 0 16) 2658405285545822541398922477208337406 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_26_16_20 : part kit data 2 2 1 [33, 136] (win p22_26 16 4) 416734509745175638978404809099642065 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_26Join_0_20 : part kit data 2 2 1 [33, 136] (win p22_26 0 20) 2658455991569831745807614120560689151 = true :=
  splitPart (i:=0) (n:=16) (m:=4) block2221_26_0_16 block2221_26_16_20 (by decide +kernel)
theorem head2221_26 : [[33, 136]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_26) (n:=20) (by decide +kernel) block2221_26Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_26Unit : (win reps2 26 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 26 1 = [[33, 136]] by decide +kernel]
  exact head2221_26
theorem block2221_27_0_15 : part kit data 2 2 1 [33, 144] (win p22_27 0 15) 2650667546165972551591970562154430461 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_27_15_20 : part kit data 2 2 1 [33, 144] (win p22_27 15 5) 1700801819087228015127165199304837314 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_27Join_0_20 : part kit data 2 2 1 [33, 144] (win p22_27 0 20) 2658455991569831745807614120560689151 = true :=
  splitPart (i:=0) (n:=15) (m:=5) block2221_27_0_15 block2221_27_15_20 (by decide +kernel)
theorem head2221_27 : [[33, 144]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_27) (n:=20) (by decide +kernel) block2221_27Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_27Unit : (win reps2 27 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 27 1 = [[33, 144]] by decide +kernel]
  exact head2221_27
theorem block2221_28_0_15 : part kit data 2 2 1 [33, 258] (win p22_28 0 15) 2658412891449423893629841734277002239 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_28_15_19 : part kit data 2 2 1 [33, 258] (win p22_28 15 4) 1673260842027928558173951869902531969 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_28Join_0_19 : part kit data 2 2 1 [33, 258] (win p22_28 0 19) 2658455991569831745807614120560689151 = true :=
  splitPart (i:=0) (n:=15) (m:=4) block2221_28_0_15 block2221_28_15_19 (by decide +kernel)
theorem head2221_28 : [[33, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_28) (n:=19) (by decide +kernel) block2221_28Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_28Unit : (win reps2 28 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 28 1 = [[33, 258]] by decide +kernel]
  exact head2221_28
theorem block2221_29_0_14 : part kit data 2 2 1 [36, 72] (win p22_29 0 14) 2657724557110634953268159090108898297 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_29_14_20 : part kit data 2 2 1 [36, 72] (win p22_29 14 6) 364192339975706511737715254479382518 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_29Join_0_20 : part kit data 2 2 1 [36, 72] (win p22_29 0 20) 2658455991569831745807614120560689151 = true :=
  splitPart (i:=0) (n:=14) (m:=6) block2221_29_0_14 block2221_29_14_20 (by decide +kernel)
theorem head2221_29 : [[36, 72]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_29) (n:=20) (by decide +kernel) block2221_29Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_29Unit : (win reps2 29 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 29 1 = [[36, 72]] by decide +kernel]
  exact head2221_29
theorem block2221_30_0_15 : part kit data 2 2 1 [36, 136] (win p22_30 0 15) 2658273449187057478827983310505900031 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_30_15_20 : part kit data 2 2 1 [36, 136] (win p22_30 15 5) 851761608388558756073662660102786209 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_30Join_0_20 : part kit data 2 2 1 [36, 136] (win p22_30 0 20) 2658455991569831745807614120560689151 = true :=
  splitPart (i:=0) (n:=15) (m:=5) block2221_30_0_15 block2221_30_15_20 (by decide +kernel)
theorem head2221_30 : [[36, 136]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_30) (n:=20) (by decide +kernel) block2221_30Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_30Unit : (win reps2 30 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 30 1 = [[36, 136]] by decide +kernel]
  exact head2221_30
theorem block2221_31_0_15 : part kit data 2 2 1 [36, 144] (win p22_31 0 15) 2489706185211124814717423331565369343 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_31_15_19 : part kit data 2 2 1 [36, 144] (win p22_31 15 4) 1949788908424404119904254742413510920 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_31Join_0_19 : part kit data 2 2 1 [36, 144] (win p22_31 0 19) 2658455991569831745807614120560689151 = true :=
  splitPart (i:=0) (n:=15) (m:=4) block2221_31_0_15 block2221_31_15_19 (by decide +kernel)
theorem head2221_31 : [[36, 144]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_31) (n:=19) (by decide +kernel) block2221_31Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_31Unit : (win reps2 31 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 31 1 = [[36, 144]] by decide +kernel]
  exact head2221_31

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY10

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY10
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_32_0_16 : part kit data 2 2 1 [36, 257] (win p22_32 0 16) 2658455991569831671444174874387382271 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_32_16_19 : part kit data 2 2 1 [36, 257] (win p22_32 16 3) 706152433729363849184617083207188736 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_32Join_0_19 : part kit data 2 2 1 [36, 257] (win p22_32 0 19) 2658455991569831745807614120560689151 = true :=
  splitPart (i:=0) (n:=16) (m:=3) block2221_32_0_16 block2221_32_16_19 (by decide +kernel)
theorem head2221_32 : [[36, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_32) (n:=19) (by decide +kernel) block2221_32Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_32Unit : (win reps2 32 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 32 1 = [[36, 257]] by decide +kernel]
  exact head2221_32
theorem block2221_33_0_16 : part kit data 2 2 1 [48, 72] (win p22_33 0 16) 2658455991569831745626339835365028863 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_33_16_19 : part kit data 2 2 1 [48, 72] (win p22_33 16 3) 183809339450983711095945468005392 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_33Join_0_19 : part kit data 2 2 1 [48, 72] (win p22_33 0 19) 2658455991569831745807614120560689151 = true :=
  splitPart (i:=0) (n:=16) (m:=3) block2221_33_0_16 block2221_33_16_19 (by decide +kernel)
theorem head2221_33 : [[48, 72]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_33) (n:=19) (by decide +kernel) block2221_33Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_33Unit : (win reps2 33 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 33 1 = [[48, 72]] by decide +kernel]
  exact head2221_33
theorem block2221_34_0_15 : part kit data 2 2 1 [48, 136] (win p22_34 0 15) 2658455991569831745627329393644789727 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_34_15_18 : part kit data 2 2 1 [48, 136] (win p22_34 15 3) 332472288700351091124745577740509619 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_34Join_0_18 : part kit data 2 2 1 [48, 136] (win p22_34 0 18) 2658455991569831745807614120560689151 = true :=
  splitPart (i:=0) (n:=15) (m:=3) block2221_34_0_15 block2221_34_15_18 (by decide +kernel)
theorem head2221_34 : [[48, 136]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_34) (n:=18) (by decide +kernel) block2221_34Join_0_18) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_34Unit : (win reps2 34 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 34 1 = [[48, 136]] by decide +kernel]
  exact head2221_34
theorem block2221_35_0_15 : part kit data 2 2 1 [48, 257] (win p22_35 0 15) 2637686801330984531437513454133402623 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_35_15_21 : part kit data 2 2 1 [48, 257] (win p22_35 15 6) 900233842676453027431706766022274768 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_35Join_0_21 : part kit data 2 2 1 [48, 257] (win p22_35 0 21) 2658455991569831745807614120560689151 = true :=
  splitPart (i:=0) (n:=15) (m:=6) block2221_35_0_15 block2221_35_15_21 (by decide +kernel)
theorem head2221_35 : [[48, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_35) (n:=21) (by decide +kernel) block2221_35Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_35Unit : (win reps2 35 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 35 1 = [[48, 257]] by decide +kernel]
  exact head2221_35
theorem block2221_36_0_15 : part kit data 2 2 1 [136, 257] (win p22_36 0 15) 2658455991260346656361497341972185087 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_36_15_18 : part kit data 2 2 1 [136, 257] (win p22_36 15 3) 171995222503601299131020582557057024 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_36Join_0_18 : part kit data 2 2 1 [136, 257] (win p22_36 0 18) 2658455991569831745807614120560689151 = true :=
  splitPart (i:=0) (n:=15) (m:=3) block2221_36_0_15 block2221_36_15_18 (by decide +kernel)
theorem head2221_36 : [[136, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_36) (n:=18) (by decide +kernel) block2221_36Join_0_18) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_36Unit : (win reps2 36 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 36 1 = [[136, 257]] by decide +kernel]
  exact head2221_36

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY10

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY10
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
theorem book2221Join_11_13 : (win reps2 11 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=11) (n:=1) (m:=1) head2221_11Unit head2221_12Unit
theorem book2221Join_9_13 : (win reps2 9 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=9) (n:=2) (m:=2) book2221Join_9_11 book2221Join_11_13
theorem book2221Join_13_15 : (win reps2 13 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=13) (n:=1) (m:=1) head2221_13Unit head2221_14Unit
theorem book2221Join_16_18 : (win reps2 16 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=16) (n:=1) (m:=1) head2221_16Unit head2221_17Unit
theorem book2221Join_15_18 : (win reps2 15 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=15) (n:=1) (m:=2) head2221_15Unit book2221Join_16_18
theorem book2221Join_13_18 : (win reps2 13 5).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=13) (n:=2) (m:=3) book2221Join_13_15 book2221Join_15_18
theorem book2221Join_9_18 : (win reps2 9 9).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=9) (n:=4) (m:=5) book2221Join_9_13 book2221Join_13_18
theorem book2221Join_0_18 : (win reps2 0 18).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=9) (m:=9) book2221Join_0_9 book2221Join_9_18
theorem book2221Join_18_20 : (win reps2 18 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=18) (n:=1) (m:=1) head2221_18Unit head2221_19Unit
theorem book2221Join_20_22 : (win reps2 20 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=20) (n:=1) (m:=1) head2221_20Unit head2221_21Unit
theorem book2221Join_18_22 : (win reps2 18 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=18) (n:=2) (m:=2) book2221Join_18_20 book2221Join_20_22
theorem book2221Join_22_24 : (win reps2 22 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=22) (n:=1) (m:=1) head2221_22Unit head2221_23Unit
theorem book2221Join_25_27 : (win reps2 25 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=25) (n:=1) (m:=1) head2221_25Unit head2221_26Unit
theorem book2221Join_24_27 : (win reps2 24 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=24) (n:=1) (m:=2) head2221_24Unit book2221Join_25_27
theorem book2221Join_22_27 : (win reps2 22 5).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=22) (n:=2) (m:=3) book2221Join_22_24 book2221Join_24_27
theorem book2221Join_18_27 : (win reps2 18 9).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=18) (n:=4) (m:=5) book2221Join_18_22 book2221Join_22_27
theorem book2221Join_27_29 : (win reps2 27 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=27) (n:=1) (m:=1) head2221_27Unit head2221_28Unit
theorem book2221Join_30_32 : (win reps2 30 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=30) (n:=1) (m:=1) head2221_30Unit head2221_31Unit
theorem book2221Join_29_32 : (win reps2 29 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=29) (n:=1) (m:=2) head2221_29Unit book2221Join_30_32
theorem book2221Join_27_32 : (win reps2 27 5).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=27) (n:=2) (m:=3) book2221Join_27_29 book2221Join_29_32
theorem book2221Join_32_34 : (win reps2 32 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=32) (n:=1) (m:=1) head2221_32Unit head2221_33Unit
theorem book2221Join_35_37 : (win reps2 35 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=35) (n:=1) (m:=1) head2221_35Unit head2221_36Unit
theorem book2221Join_34_37 : (win reps2 34 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=34) (n:=1) (m:=2) head2221_34Unit book2221Join_35_37
theorem book2221Join_32_37 : (win reps2 32 5).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=32) (n:=2) (m:=3) book2221Join_32_34 book2221Join_34_37
theorem book2221Join_27_37 : (win reps2 27 10).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=27) (n:=5) (m:=5) book2221Join_27_32 book2221Join_32_37
theorem book2221Join_18_37 : (win reps2 18 19).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=18) (n:=9) (m:=10) book2221Join_18_27 book2221Join_27_37
theorem book2221Join_0_37 : (win reps2 0 37).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=18) (m:=19) book2221Join_0_18 book2221Join_18_37
theorem book2221 : (kit.heads 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  endAll (xs:=reps2) (n:=37) (by decide +kernel) book2221Join_0_37

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY10

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY10
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem allBook : Book kit data bundle :=
  dispatch kit data bundle book4300 book4210 book4111 book3310 book3220 book3211 book2221
theorem allPending : kit.Pending bundle := pending kit data bundle allFacts allBook

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY10

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY10
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem cellInput : OddFive.Cells.CellsOK kit := OddFive.Cells.Y10.asCells (K:=kit) (by decide +kernel)

theorem assembled : ∃ K : Slim.Kit roots, OddFive.Cells.CellsOK K ∧ K.Checked := by
  refine ⟨kit,cellInput,?_⟩
  intro a b c d hs q hq
  exact ⟨kit.lookup bundle a b q, allPending a b c d hs q hq⟩

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY10
