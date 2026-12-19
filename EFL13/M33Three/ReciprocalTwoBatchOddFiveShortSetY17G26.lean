module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY17G3
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY17
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_16_0_16 : part kit data 2 2 1 [9, 20] (win p22_16 0 16) 2658455991550186701238867599841820671 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_16_16_18 : part kit data 2 2 1 [9, 20] (win p22_16 16 2) 324530030310139640030612928266240 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_16Join_0_18 : part kit data 2 2 1 [9, 20] (win p22_16 0 18) 2658455991569831745807614120560689151 = true :=
  splitPart (i:=0) (n:=16) (m:=2) block2221_16_0_16 block2221_16_16_18 (by decide +kernel)
theorem head2221_16 : [[9, 20]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_16) (n:=18) (by decide +kernel) block2221_16Join_0_18) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_16Unit : (win reps2 16 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 16 1 = [[9, 20]] by decide +kernel]
  exact head2221_16
theorem block2221_17_0_14 : part kit data 2 2 1 [9, 34] (win p22_17 0 14) 2658455991569831745807614120560689151 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_17 : [[9, 34]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_17) (n:=14) (by decide +kernel) block2221_17_0_14) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_17Unit : (win reps2 17 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 17 1 = [[9, 34]] by decide +kernel]
  exact head2221_17
theorem block2221_18_0_15 : part kit data 2 2 1 [9, 68] (win p22_18 0 15) 2658455991569831745807614120560689151 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_18 : [[9, 68]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_18) (n:=15) (by decide +kernel) block2221_18_0_15) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_18Unit : (win reps2 18 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 18 1 = [[9, 68]] by decide +kernel]
  exact head2221_18
theorem block2221_19_0_16 : part kit data 2 2 1 [9, 80] (win p22_19 0 16) 2658455991569831745807614120560689151 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_19 : [[9, 80]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_19) (n:=16) (by decide +kernel) block2221_19_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_19Unit : (win reps2 19 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 19 1 = [[9, 80]] by decide +kernel]
  exact head2221_19
theorem block2221_20_0_16 : part kit data 2 2 1 [9, 96] (win p22_20 0 16) 2658455991569831745807614120560689151 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_20 : [[9, 96]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_20) (n:=16) (by decide +kernel) block2221_20_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_20Unit : (win reps2 20 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 20 1 = [[9, 96]] by decide +kernel]
  exact head2221_20
theorem block2221_21_0_15 : part kit data 2 2 1 [9, 130] (win p22_21 0 15) 2658455991569831745807614120560689151 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_21 : [[9, 130]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_21) (n:=15) (by decide +kernel) block2221_21_0_15) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_21Unit : (win reps2 21 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 21 1 = [[9, 130]] by decide +kernel]
  exact head2221_21
theorem block2221_22_0_15 : part kit data 2 2 1 [9, 132] (win p22_22 0 15) 1993841993677373809355710590420516863 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_22_15_16 : part kit data 2 2 1 [9, 132] (win p22_22 15 1) 664613998008518375482614972191670272 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_22Join_0_16 : part kit data 2 2 1 [9, 132] (win p22_22 0 16) 2658455991569831745807614120560689151 = true :=
  splitPart (i:=0) (n:=15) (m:=1) block2221_22_0_15 block2221_22_15_16 (by decide +kernel)
theorem head2221_22 : [[9, 132]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_22) (n:=16) (by decide +kernel) block2221_22Join_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_22Unit : (win reps2 22 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 22 1 = [[9, 132]] by decide +kernel]
  exact head2221_22
theorem block2221_23_0_14 : part kit data 2 2 1 [9, 384] (win p22_23 0 14) 2658455991569831745807614120560689151 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_23 : [[9, 384]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_23) (n:=14) (by decide +kernel) block2221_23_0_14) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_23Unit : (win reps2 23 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 23 1 = [[9, 384]] by decide +kernel]
  exact head2221_23

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY17

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY17
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_24_0_15 : part kit data 2 2 1 [10, 20] (win p22_24 0 15) 2658455991569831450515593753123602431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_24_15_17 : part kit data 2 2 1 [10, 20] (win p22_24 15 2) 332712650854842507100097198329719296 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_24Join_0_17 : part kit data 2 2 1 [10, 20] (win p22_24 0 17) 2658455991569831745807614120560689151 = true :=
  splitPart (i:=0) (n:=15) (m:=2) block2221_24_0_15 block2221_24_15_17 (by decide +kernel)
theorem head2221_24 : [[10, 20]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_24) (n:=17) (by decide +kernel) block2221_24Join_0_17) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_24Unit : (win reps2 24 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 24 1 = [[10, 20]] by decide +kernel]
  exact head2221_24
theorem block2221_25_0_15 : part kit data 2 2 1 [10, 33] (win p22_25 0 15) 2658455674657181688750263746384887807 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_25_15_16 : part kit data 2 2 1 [10, 33] (win p22_25 15 1) 664620672865149781795630591585026048 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_25Join_0_16 : part kit data 2 2 1 [10, 33] (win p22_25 0 16) 2658455991569831745807614120560689151 = true :=
  splitPart (i:=0) (n:=15) (m:=1) block2221_25_0_15 block2221_25_15_16 (by decide +kernel)
theorem head2221_25 : [[10, 33]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_25) (n:=16) (by decide +kernel) block2221_25Join_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_25Unit : (win reps2 25 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 25 1 = [[10, 33]] by decide +kernel]
  exact head2221_25
theorem block2221_26_0_16 : part kit data 2 2 1 [10, 65] (win p22_26 0 16) 2658455991568622782801495893211086847 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_26_16_19 : part kit data 2 2 1 [10, 65] (win p22_26 16 3) 10397281407151714862178993843601472 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_26Join_0_19 : part kit data 2 2 1 [10, 65] (win p22_26 0 19) 2658455991569831745807614120560689151 = true :=
  splitPart (i:=0) (n:=16) (m:=3) block2221_26_0_16 block2221_26_16_19 (by decide +kernel)
theorem head2221_26 : [[10, 65]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_26) (n:=19) (by decide +kernel) block2221_26Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_26Unit : (win reps2 26 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 26 1 = [[10, 65]] by decide +kernel]
  exact head2221_26
theorem block2221_27_0_14 : part kit data 2 2 1 [10, 68] (win p22_27 0 14) 2658455991569831745807614120560689151 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_27 : [[10, 68]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_27) (n:=14) (by decide +kernel) block2221_27_0_14) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_27Unit : (win reps2 27 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 27 1 = [[10, 68]] by decide +kernel]
  exact head2221_27
theorem block2221_28_0_16 : part kit data 2 2 1 [10, 80] (win p22_28 0 16) 2658455991569831745807614120560689151 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_28 : [[10, 80]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_28) (n:=16) (by decide +kernel) block2221_28_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_28Unit : (win reps2 28 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 28 1 = [[10, 80]] by decide +kernel]
  exact head2221_28
theorem block2221_29_0_16 : part kit data 2 2 1 [10, 96] (win p22_29 0 16) 2658455991569831745807473383072333823 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_29_16_17 : part kit data 2 2 1 [10, 96] (win p22_29 16 1) 353603529107437592207406425582141440 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_29Join_0_17 : part kit data 2 2 1 [10, 96] (win p22_29 0 17) 2658455991569831745807614120560689151 = true :=
  splitPart (i:=0) (n:=16) (m:=1) block2221_29_0_16 block2221_29_16_17 (by decide +kernel)
theorem head2221_29 : [[10, 96]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_29) (n:=17) (by decide +kernel) block2221_29Join_0_17) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_29Unit : (win reps2 29 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 29 1 = [[10, 96]] by decide +kernel]
  exact head2221_29
theorem block2221_30_0_16 : part kit data 2 2 1 [10, 129] (win p22_30 0 16) 2658455991569831745789599721984098303 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_30_16_17 : part kit data 2 2 1 [10, 129] (win p22_30 16 1) 12027468894970165937508067749920768 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_30Join_0_17 : part kit data 2 2 1 [10, 129] (win p22_30 0 17) 2658455991569831745807614120560689151 = true :=
  splitPart (i:=0) (n:=16) (m:=1) block2221_30_0_16 block2221_30_16_17 (by decide +kernel)
theorem head2221_30 : [[10, 129]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_30) (n:=17) (by decide +kernel) block2221_30Join_0_17) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_30Unit : (win reps2 30 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 30 1 = [[10, 129]] by decide +kernel]
  exact head2221_30
theorem block2221_31_0_16 : part kit data 2 2 1 [10, 132] (win p22_31 0 16) 2658455357725188818579079305413492735 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_31_16_18 : part kit data 2 2 1 [10, 132] (win p22_31 16 2) 246598025794741896279942203081728 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_31Join_0_18 : part kit data 2 2 1 [10, 132] (win p22_31 0 18) 2658455991569831745807614120560689151 = true :=
  splitPart (i:=0) (n:=16) (m:=2) block2221_31_0_16 block2221_31_16_18 (by decide +kernel)
theorem head2221_31 : [[10, 132]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_31) (n:=18) (by decide +kernel) block2221_31Join_0_18) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_31Unit : (win reps2 31 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 31 1 = [[10, 132]] by decide +kernel]
  exact head2221_31

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY17
