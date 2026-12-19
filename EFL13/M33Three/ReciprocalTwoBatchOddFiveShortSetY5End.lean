module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY5G3
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY5G30
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY5G32
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY5G6
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY5G9
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY5G12
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY5G18
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY5G24
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePalette
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCellsY5End
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_48_0_14 : part kit data 2 2 1 [24, 192] (win p22_48 0 14) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_48 : [[24, 192]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_48) (n:=14) (by decide +kernel) block2221_48_0_14) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_48Unit : (win reps2 48 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 48 1 = [[24, 192]] by decide +kernel]
  exact head2221_48
theorem block2221_49_0_14 : part kit data 2 2 1 [24, 257] (win p22_49 0 14) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_49 : [[24, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_49) (n:=14) (by decide +kernel) block2221_49_0_14) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_49Unit : (win reps2 49 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 49 1 = [[24, 257]] by decide +kernel]
  exact head2221_49
theorem block2221_50_0_12 : part kit data 2 2 1 [24, 258] (win p22_50 0 12) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_50 : [[24, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_50) (n:=12) (by decide +kernel) block2221_50_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_50Unit : (win reps2 50 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 50 1 = [[24, 258]] by decide +kernel]
  exact head2221_50
theorem block2221_51_0_16 : part kit data 2 2 1 [24, 260] (win p22_51 0 16) 595494142111642235503041837091270950911 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_51_16_17 : part kit data 2 2 1 [24, 260] (win p22_51 16 1) 90470580552242924373294580477414342786 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_51Join_0_17 : part kit data 2 2 1 [24, 260] (win p22_51 0 17) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=16) (m:=1) block2221_51_0_16 block2221_51_16_17 (by decide +kernel)
theorem head2221_51 : [[24, 260]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_51) (n:=17) (by decide +kernel) block2221_51Join_0_17) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_51Unit : (win reps2 51 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 51 1 = [[24, 260]] by decide +kernel]
  exact head2221_51
theorem block2221_52_0_16 : part kit data 2 2 1 [65, 132] (win p22_52 0 16) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_52 : [[65, 132]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_52) (n:=16) (by decide +kernel) block2221_52_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_52Unit : (win reps2 52 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 52 1 = [[65, 132]] by decide +kernel]
  exact head2221_52
theorem block2221_53_0_15 : part kit data 2 2 1 [65, 160] (win p22_53 0 15) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_53 : [[65, 160]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_53) (n:=15) (by decide +kernel) block2221_53_0_15) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_53Unit : (win reps2 53 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 53 1 = [[65, 160]] by decide +kernel]
  exact head2221_53
theorem block2221_54_0_16 : part kit data 2 2 1 [65, 258] (win p22_54 0 16) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_54 : [[65, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_54) (n:=16) (by decide +kernel) block2221_54_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_54Unit : (win reps2 54 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 54 1 = [[65, 258]] by decide +kernel]
  exact head2221_54
theorem block2221_55_0_15 : part kit data 2 2 1 [65, 260] (win p22_55 0 15) 680564733841876851073737583769860177919 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_55_15_16 : part kit data 2 2 1 [65, 260] (win p22_55 15 1) 511752779724072058936369413347196534784 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_55Join_0_16 : part kit data 2 2 1 [65, 260] (win p22_55 0 16) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=15) (m:=1) block2221_55_0_15 block2221_55_15_16 (by decide +kernel)
theorem head2221_55 : [[65, 260]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_55) (n:=16) (by decide +kernel) block2221_55Join_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_55Unit : (win reps2 55 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 55 1 = [[65, 260]] by decide +kernel]
  exact head2221_55

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY5

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_56_0_14 : part kit data 2 2 1 [65, 264] (win p22_56 0 14) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_56 : [[65, 264]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_56) (n:=14) (by decide +kernel) block2221_56_0_14) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_56Unit : (win reps2 56 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 56 1 = [[65, 264]] by decide +kernel]
  exact head2221_56
theorem block2221_57_0_15 : part kit data 2 2 1 [66, 132] (win p22_57 0 15) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_57 : [[66, 132]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_57) (n:=15) (by decide +kernel) block2221_57_0_15) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_57Unit : (win reps2 57 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 57 1 = [[66, 132]] by decide +kernel]
  exact head2221_57
theorem block2221_58_0_14 : part kit data 2 2 1 [66, 160] (win p22_58 0 14) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_58 : [[66, 160]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_58) (n:=14) (by decide +kernel) block2221_58_0_14) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_58Unit : (win reps2 58 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 58 1 = [[66, 160]] by decide +kernel]
  exact head2221_58
theorem block2221_59_0_15 : part kit data 2 2 1 [66, 257] (win p22_59 0 15) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_59 : [[66, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_59) (n:=15) (by decide +kernel) block2221_59_0_15) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_59Unit : (win reps2 59 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 59 1 = [[66, 257]] by decide +kernel]
  exact head2221_59
theorem block2221_60_0_13 : part kit data 2 2 1 [66, 260] (win p22_60 0 13) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_60 : [[66, 260]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_60) (n:=13) (by decide +kernel) block2221_60_0_13) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_60Unit : (win reps2 60 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 60 1 = [[66, 260]] by decide +kernel]
  exact head2221_60
theorem block2221_61_0_13 : part kit data 2 2 1 [66, 264] (win p22_61 0 13) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_61 : [[66, 264]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_61) (n:=13) (by decide +kernel) block2221_61_0_13) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_61Unit : (win reps2 61 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 61 1 = [[66, 264]] by decide +kernel]
  exact head2221_61
theorem block2221_62_0_13 : part kit data 2 2 1 [80, 160] (win p22_62 0 13) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_62 : [[80, 160]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_62) (n:=13) (by decide +kernel) block2221_62_0_13) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_62Unit : (win reps2 62 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 62 1 = [[80, 160]] by decide +kernel]
  exact head2221_62
theorem block2221_63_0_13 : part kit data 2 2 1 [80, 257] (win p22_63 0 13) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_63 : [[80, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_63) (n:=13) (by decide +kernel) block2221_63_0_13) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_63Unit : (win reps2 63 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 63 1 = [[80, 257]] by decide +kernel]
  exact head2221_63

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY5

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_64_0_14 : part kit data 2 2 1 [80, 258] (win p22_64 0 14) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_64 : [[80, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_64) (n:=14) (by decide +kernel) block2221_64_0_14) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_64Unit : (win reps2 64 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 64 1 = [[80, 258]] by decide +kernel]
  exact head2221_64
theorem block2221_65_0_13 : part kit data 2 2 1 [80, 260] (win p22_65 0 13) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_65 : [[80, 260]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_65) (n:=13) (by decide +kernel) block2221_65_0_13) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_65Unit : (win reps2 65 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 65 1 = [[80, 260]] by decide +kernel]
  exact head2221_65
theorem block2221_66_0_14 : part kit data 2 2 1 [80, 264] (win p22_66 0 14) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_66 : [[80, 264]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_66) (n:=14) (by decide +kernel) block2221_66_0_14) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_66Unit : (win reps2 66 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 66 1 = [[80, 264]] by decide +kernel]
  exact head2221_66
theorem block2221_67_0_15 : part kit data 2 2 1 [192, 257] (win p22_67 0 15) 680232426842930688513790293057766121461 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_67_15_17 : part kit data 2 2 1 [192, 257] (win p22_67 15 2) 42867602969288602724301699732530571406 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_67Join_0_17 : part kit data 2 2 1 [192, 257] (win p22_67 0 17) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=15) (m:=2) block2221_67_0_15 block2221_67_15_17 (by decide +kernel)
theorem head2221_67 : [[192, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_67) (n:=17) (by decide +kernel) block2221_67Join_0_17) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_67Unit : (win reps2 67 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 67 1 = [[192, 257]] by decide +kernel]
  exact head2221_67
theorem block2221_68_0_16 : part kit data 2 2 1 [192, 258] (win p22_68 0 16) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_68 : [[192, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_68) (n:=16) (by decide +kernel) block2221_68_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_68Unit : (win reps2 68 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 68 1 = [[192, 258]] by decide +kernel]
  exact head2221_68
theorem block2221_69_0_13 : part kit data 2 2 1 [192, 264] (win p22_69 0 13) 680564733841876926926749214863536422911 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_69 : [[192, 264]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_69) (n:=13) (by decide +kernel) block2221_69_0_13) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_69Unit : (win reps2 69 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 69 1 = [[192, 264]] by decide +kernel]
  exact head2221_69

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY5

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY5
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
theorem book2221Join_15_17 : (win reps2 15 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=15) (n:=1) (m:=1) head2221_15Unit head2221_16Unit
theorem book2221Join_14_17 : (win reps2 14 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=14) (n:=1) (m:=2) head2221_14Unit book2221Join_15_17
theorem book2221Join_12_17 : (win reps2 12 5).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=12) (n:=2) (m:=3) book2221Join_12_14 book2221Join_14_17
theorem book2221Join_8_17 : (win reps2 8 9).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=8) (n:=4) (m:=5) book2221Join_8_12 book2221Join_12_17
theorem book2221Join_0_17 : (win reps2 0 17).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=8) (m:=9) book2221Join_0_8 book2221Join_8_17
theorem book2221Join_17_19 : (win reps2 17 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=17) (n:=1) (m:=1) head2221_17Unit head2221_18Unit
theorem book2221Join_19_21 : (win reps2 19 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=19) (n:=1) (m:=1) head2221_19Unit head2221_20Unit
theorem book2221Join_17_21 : (win reps2 17 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=17) (n:=2) (m:=2) book2221Join_17_19 book2221Join_19_21
theorem book2221Join_21_23 : (win reps2 21 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=21) (n:=1) (m:=1) head2221_21Unit head2221_22Unit
theorem book2221Join_24_26 : (win reps2 24 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=24) (n:=1) (m:=1) head2221_24Unit head2221_25Unit
theorem book2221Join_23_26 : (win reps2 23 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=23) (n:=1) (m:=2) head2221_23Unit book2221Join_24_26
theorem book2221Join_21_26 : (win reps2 21 5).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=21) (n:=2) (m:=3) book2221Join_21_23 book2221Join_23_26
theorem book2221Join_17_26 : (win reps2 17 9).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=17) (n:=4) (m:=5) book2221Join_17_21 book2221Join_21_26
theorem book2221Join_26_28 : (win reps2 26 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=26) (n:=1) (m:=1) head2221_26Unit head2221_27Unit
theorem book2221Join_28_30 : (win reps2 28 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=28) (n:=1) (m:=1) head2221_28Unit head2221_29Unit
theorem book2221Join_26_30 : (win reps2 26 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=26) (n:=2) (m:=2) book2221Join_26_28 book2221Join_28_30
theorem book2221Join_30_32 : (win reps2 30 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=30) (n:=1) (m:=1) head2221_30Unit head2221_31Unit
theorem book2221Join_33_35 : (win reps2 33 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=33) (n:=1) (m:=1) head2221_33Unit head2221_34Unit
theorem book2221Join_32_35 : (win reps2 32 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=32) (n:=1) (m:=2) head2221_32Unit book2221Join_33_35
theorem book2221Join_30_35 : (win reps2 30 5).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=30) (n:=2) (m:=3) book2221Join_30_32 book2221Join_32_35
theorem book2221Join_26_35 : (win reps2 26 9).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=26) (n:=4) (m:=5) book2221Join_26_30 book2221Join_30_35
theorem book2221Join_17_35 : (win reps2 17 18).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=17) (n:=9) (m:=9) book2221Join_17_26 book2221Join_26_35
theorem book2221Join_0_35 : (win reps2 0 35).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=17) (m:=18) book2221Join_0_17 book2221Join_17_35
theorem book2221Join_35_37 : (win reps2 35 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=35) (n:=1) (m:=1) head2221_35Unit head2221_36Unit
theorem book2221Join_37_39 : (win reps2 37 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=37) (n:=1) (m:=1) head2221_37Unit head2221_38Unit
theorem book2221Join_35_39 : (win reps2 35 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=35) (n:=2) (m:=2) book2221Join_35_37 book2221Join_37_39
theorem book2221Join_39_41 : (win reps2 39 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=39) (n:=1) (m:=1) head2221_39Unit head2221_40Unit
theorem book2221Join_41_43 : (win reps2 41 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=41) (n:=1) (m:=1) head2221_41Unit head2221_42Unit
theorem book2221Join_39_43 : (win reps2 39 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=39) (n:=2) (m:=2) book2221Join_39_41 book2221Join_41_43
theorem book2221Join_35_43 : (win reps2 35 8).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=35) (n:=4) (m:=4) book2221Join_35_39 book2221Join_39_43
theorem book2221Join_43_45 : (win reps2 43 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=43) (n:=1) (m:=1) head2221_43Unit head2221_44Unit
theorem book2221Join_45_47 : (win reps2 45 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=45) (n:=1) (m:=1) head2221_45Unit head2221_46Unit
theorem book2221Join_43_47 : (win reps2 43 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=43) (n:=2) (m:=2) book2221Join_43_45 book2221Join_45_47
theorem book2221Join_47_49 : (win reps2 47 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=47) (n:=1) (m:=1) head2221_47Unit head2221_48Unit
theorem book2221Join_50_52 : (win reps2 50 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=50) (n:=1) (m:=1) head2221_50Unit head2221_51Unit
theorem book2221Join_49_52 : (win reps2 49 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=49) (n:=1) (m:=2) head2221_49Unit book2221Join_50_52
theorem book2221Join_47_52 : (win reps2 47 5).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=47) (n:=2) (m:=3) book2221Join_47_49 book2221Join_49_52
theorem book2221Join_43_52 : (win reps2 43 9).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=43) (n:=4) (m:=5) book2221Join_43_47 book2221Join_47_52
theorem book2221Join_35_52 : (win reps2 35 17).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=35) (n:=8) (m:=9) book2221Join_35_43 book2221Join_43_52
theorem book2221Join_52_54 : (win reps2 52 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=52) (n:=1) (m:=1) head2221_52Unit head2221_53Unit
theorem book2221Join_54_56 : (win reps2 54 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=54) (n:=1) (m:=1) head2221_54Unit head2221_55Unit
theorem book2221Join_52_56 : (win reps2 52 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=52) (n:=2) (m:=2) book2221Join_52_54 book2221Join_54_56
theorem book2221Join_56_58 : (win reps2 56 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=56) (n:=1) (m:=1) head2221_56Unit head2221_57Unit
theorem book2221Join_59_61 : (win reps2 59 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=59) (n:=1) (m:=1) head2221_59Unit head2221_60Unit
theorem book2221Join_58_61 : (win reps2 58 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=58) (n:=1) (m:=2) head2221_58Unit book2221Join_59_61
theorem book2221Join_56_61 : (win reps2 56 5).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=56) (n:=2) (m:=3) book2221Join_56_58 book2221Join_58_61
theorem book2221Join_52_61 : (win reps2 52 9).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=52) (n:=4) (m:=5) book2221Join_52_56 book2221Join_56_61
theorem book2221Join_61_63 : (win reps2 61 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=61) (n:=1) (m:=1) head2221_61Unit head2221_62Unit
theorem book2221Join_63_65 : (win reps2 63 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=63) (n:=1) (m:=1) head2221_63Unit head2221_64Unit
theorem book2221Join_61_65 : (win reps2 61 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=61) (n:=2) (m:=2) book2221Join_61_63 book2221Join_63_65
theorem book2221Join_65_67 : (win reps2 65 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=65) (n:=1) (m:=1) head2221_65Unit head2221_66Unit
theorem book2221Join_68_70 : (win reps2 68 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=68) (n:=1) (m:=1) head2221_68Unit head2221_69Unit
theorem book2221Join_67_70 : (win reps2 67 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=67) (n:=1) (m:=2) head2221_67Unit book2221Join_68_70
theorem book2221Join_65_70 : (win reps2 65 5).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=65) (n:=2) (m:=3) book2221Join_65_67 book2221Join_67_70
theorem book2221Join_61_70 : (win reps2 61 9).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=61) (n:=4) (m:=5) book2221Join_61_65 book2221Join_65_70
theorem book2221Join_52_70 : (win reps2 52 18).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=52) (n:=9) (m:=9) book2221Join_52_61 book2221Join_61_70
theorem book2221Join_35_70 : (win reps2 35 35).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=35) (n:=17) (m:=18) book2221Join_35_52 book2221Join_52_70
theorem book2221Join_0_70 : (win reps2 0 70).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=35) (m:=35) book2221Join_0_35 book2221Join_35_70
theorem book2221 : (kit.heads 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  endAll (xs:=reps2) (n:=70) (by decide +kernel) book2221Join_0_70

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY5

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem allBook : Book kit data bundle :=
  dispatch kit data bundle book4300 book4210 book4111 book3310 book3220 book3211 book2221
theorem allPending : kit.Pending bundle := pending kit data bundle allFacts allBook

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY5

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY5
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem cellInput : OddFive.Cells.CellsOK kit := OddFive.Cells.Y5.asCells (K:=kit) (by decide +kernel)

theorem assembled : ∃ K : Slim.Kit roots, OddFive.Cells.CellsOK K ∧ K.Checked := by
  refine ⟨kit,cellInput,?_⟩
  intro a b c d hs q hq
  exact ⟨kit.lookup bundle a b q, allPending a b c d hs q hq⟩

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY5
