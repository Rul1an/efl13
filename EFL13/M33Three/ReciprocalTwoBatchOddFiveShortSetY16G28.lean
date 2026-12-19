module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY16G3
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY16
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_24_0_16 : part kit data 2 2 1 [10, 33] (win p22_24 0 16) 42535295231292007671233168192896499705 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_24_16_18 : part kit data 2 2 1 [10, 33] (win p22_24 16 2) 88269837687466468591994617800425494 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_24Join_0_18 : part kit data 2 2 1 [10, 33] (win p22_24 0 18) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=16) (m:=2) block2221_24_0_16 block2221_24_16_18 (by decide +kernel)
theorem head2221_24 : [[10, 33]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_24) (n:=18) (by decide +kernel) block2221_24Join_0_18) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_24Unit : (win reps2 24 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 24 1 = [[10, 33]] by decide +kernel]
  exact head2221_24
theorem block2221_25_0_14 : part kit data 2 2 1 [10, 68] (win p22_25 0 14) 5316896766067588808404038040397274547 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_25_14_22 : part kit data 2 2 1 [10, 68] (win p22_25 14 8) 39960907954263731619716624238011229772 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_25Join_0_22 : part kit data 2 2 1 [10, 68] (win p22_25 0 22) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=14) (m:=8) block2221_25_0_14 block2221_25_14_22 (by decide +kernel)
theorem head2221_25 : [[10, 68]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_25) (n:=22) (by decide +kernel) block2221_25Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_25Unit : (win reps2 25 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 25 1 = [[10, 68]] by decide +kernel]
  exact head2221_25
theorem block2221_26_0_16 : part kit data 2 2 1 [10, 80] (win p22_26 0 16) 42535295865117307932921540038767935487 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_26_16_18 : part kit data 2 2 1 [10, 80] (win p22_26 16 2) 41551170255215217004094710821683248 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_26Join_0_18 : part kit data 2 2 1 [10, 80] (win p22_26 0 18) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=16) (m:=2) block2221_26_0_16 block2221_26_16_18 (by decide +kernel)
theorem head2221_26 : [[10, 80]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_26) (n:=18) (by decide +kernel) block2221_26Join_0_18) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_26Unit : (win reps2 26 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 26 1 = [[10, 80]] by decide +kernel]
  exact head2221_26
theorem block2221_27_0_16 : part kit data 2 2 1 [10, 96] (win p22_27 0 16) 42535295865117307932921821530924514815 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_27_16_17 : part kit data 2 2 1 [10, 96] (win p22_27 16 1) 2658455991569831745807636111330181632 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_27Join_0_17 : part kit data 2 2 1 [10, 96] (win p22_27 0 17) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=16) (m:=1) block2221_27_0_16 block2221_27_16_17 (by decide +kernel)
theorem head2221_27 : [[10, 96]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_27) (n:=17) (by decide +kernel) block2221_27Join_0_17) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_27Unit : (win reps2 27 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 27 1 = [[10, 96]] by decide +kernel]
  exact head2221_27
theorem block2221_28_0_15 : part kit data 2 2 1 [10, 129] (win p22_28 0 15) 42535295865117307932921825928970991599 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_28_15_17 : part kit data 2 2 1 [10, 129] (win p22_28 15 2) 150902395101787840815608120067262481 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_28Join_0_17 : part kit data 2 2 1 [10, 129] (win p22_28 0 17) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=15) (m:=2) block2221_28_0_15 block2221_28_15_17 (by decide +kernel)
theorem head2221_28 : [[10, 129]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_28) (n:=17) (by decide +kernel) block2221_28Join_0_17) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_28Unit : (win reps2 28 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 28 1 = [[10, 129]] by decide +kernel]
  exact head2221_28
theorem block2221_29_0_16 : part kit data 2 2 1 [10, 132] (win p22_29 0 16) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_29 : [[10, 132]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_29) (n:=16) (by decide +kernel) block2221_29_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_29Unit : (win reps2 29 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 29 1 = [[10, 132]] by decide +kernel]
  exact head2221_29
theorem block2221_30_0_16 : part kit data 2 2 1 [10, 384] (win p22_30 0 16) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_30 : [[10, 384]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_30) (n:=16) (by decide +kernel) block2221_30_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_30Unit : (win reps2 30 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 30 1 = [[10, 384]] by decide +kernel]
  exact head2221_30
theorem block2221_31_0_16 : part kit data 2 2 1 [17, 34] (win p22_31 0 16) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_31 : [[17, 34]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_31) (n:=16) (by decide +kernel) block2221_31_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_31Unit : (win reps2 31 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 31 1 = [[17, 34]] by decide +kernel]
  exact head2221_31

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY16

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY16
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_32_0_17 : part kit data 2 2 1 [17, 40] (win p22_32 0 17) 42535295865117307859134849634132819967 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_32_17_18 : part kit data 2 2 1 [17, 40] (win p22_32 17 1) 8141585104460951985851285510444556288 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_32Join_0_18 : part kit data 2 2 1 [17, 40] (win p22_32 0 18) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=17) (m:=1) block2221_32_0_17 block2221_32_17_18 (by decide +kernel)
theorem head2221_32 : [[17, 40]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_32) (n:=18) (by decide +kernel) block2221_32Join_0_18) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_32Unit : (win reps2 32 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 32 1 = [[17, 40]] by decide +kernel]
  exact head2221_32
theorem block2221_33_0_16 : part kit data 2 2 1 [17, 66] (win p22_33 0 16) 42535295865117307932921825928971026411 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_33_16_17 : part kit data 2 2 1 [17, 66] (win p22_33 16 1) 127941481872591752463158930531418132 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_33Join_0_17 : part kit data 2 2 1 [17, 66] (win p22_33 0 17) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=16) (m:=1) block2221_33_0_16 block2221_33_16_17 (by decide +kernel)
theorem head2221_33 : [[17, 66]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_33) (n:=17) (by decide +kernel) block2221_33Join_0_17) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_33Unit : (win reps2 33 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 33 1 = [[17, 66]] by decide +kernel]
  exact head2221_33
theorem block2221_34_0_16 : part kit data 2 2 1 [17, 68] (win p22_34 0 16) 42535295845310267304355741530585038847 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_34_16_17 : part kit data 2 2 1 [17, 68] (win p22_34 16 1) 664938629104159146744971042490417280 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_34Join_0_17 : part kit data 2 2 1 [17, 68] (win p22_34 0 17) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=16) (m:=1) block2221_34_0_16 block2221_34_16_17 (by decide +kernel)
theorem head2221_34 : [[17, 68]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_34) (n:=17) (by decide +kernel) block2221_34Join_0_17) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_34Unit : (win reps2 34 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 34 1 = [[17, 68]] by decide +kernel]
  exact head2221_34
theorem block2221_35_0_15 : part kit data 2 2 1 [17, 96] (win p22_35 0 15) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_35 : [[17, 96]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_35) (n:=15) (by decide +kernel) block2221_35_0_15) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_35Unit : (win reps2 35 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 35 1 = [[17, 96]] by decide +kernel]
  exact head2221_35
theorem block2221_36_0_16 : part kit data 2 2 1 [17, 130] (win p22_36 0 16) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_36 : [[17, 130]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_36) (n:=16) (by decide +kernel) block2221_36_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_36Unit : (win reps2 36 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 36 1 = [[17, 130]] by decide +kernel]
  exact head2221_36
theorem block2221_37_0_15 : part kit data 2 2 1 [17, 132] (win p22_37 0 15) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_37 : [[17, 132]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_37) (n:=15) (by decide +kernel) block2221_37_0_15) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_37Unit : (win reps2 37 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 37 1 = [[17, 132]] by decide +kernel]
  exact head2221_37
theorem block2221_38_0_16 : part kit data 2 2 1 [17, 264] (win p22_38 0 16) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_38 : [[17, 264]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_38) (n:=16) (by decide +kernel) block2221_38_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_38Unit : (win reps2 38 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 38 1 = [[17, 264]] by decide +kernel]
  exact head2221_38
theorem block2221_39_0_16 : part kit data 2 2 1 [17, 384] (win p22_39 0 16) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_39 : [[17, 384]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_39) (n:=16) (by decide +kernel) block2221_39_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_39Unit : (win reps2 39 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 39 1 = [[17, 384]] by decide +kernel]
  exact head2221_39

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY16
