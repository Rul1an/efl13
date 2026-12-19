module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY11G3
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY11G20
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY11G6
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY11G12
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY11G15
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY11G18
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePalette
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCellsY11End
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY11
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_32_0_13 : part kit data 2 2 1 [17, 72] (win p22_32 0 13) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_32 : [[17, 72]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_32) (n:=13) (by decide +kernel) block2221_32_0_13) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_32Unit : (win reps2 32 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 32 1 = [[17, 72]] by decide +kernel]
  exact head2221_32
theorem block2221_33_0_15 : part kit data 2 2 1 [17, 136] (win p22_33 0 15) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_33 : [[17, 136]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_33) (n:=15) (by decide +kernel) block2221_33_0_15) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_33Unit : (win reps2 33 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 33 1 = [[17, 136]] by decide +kernel]
  exact head2221_33
theorem block2221_34_0_16 : part kit data 2 2 1 [17, 260] (win p22_34 0 16) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_34 : [[17, 260]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_34) (n:=16) (by decide +kernel) block2221_34_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_34Unit : (win reps2 34 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 34 1 = [[17, 260]] by decide +kernel]
  exact head2221_34
theorem block2221_35_0_16 : part kit data 2 2 1 [18, 36] (win p22_35 0 16) 134756329406659336861262514990612475 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_35_16_18 : part kit data 2 2 1 [18, 36] (win p22_35 16 2) 118410029386092921053968014046724300 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_35Join_0_18 : part kit data 2 2 1 [18, 36] (win p22_35 0 18) 166153499473114484112975882535043071 = true :=
  splitPart (i:=0) (n:=16) (m:=2) block2221_35_0_16 block2221_35_16_18 (by decide +kernel)
theorem head2221_35 : [[18, 36]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_35) (n:=18) (by decide +kernel) block2221_35Join_0_18) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_35Unit : (win reps2 35 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 35 1 = [[18, 36]] by decide +kernel]
  exact head2221_35
theorem block2221_36_0_13 : part kit data 2 2 1 [18, 65] (win p22_36 0 13) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_36 : [[18, 65]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_36) (n:=13) (by decide +kernel) block2221_36_0_13) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_36Unit : (win reps2 36 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 36 1 = [[18, 65]] by decide +kernel]
  exact head2221_36
theorem block2221_37_0_12 : part kit data 2 2 1 [18, 68] (win p22_37 0 12) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_37 : [[18, 68]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_37) (n:=12) (by decide +kernel) block2221_37_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_37Unit : (win reps2 37 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 37 1 = [[18, 68]] by decide +kernel]
  exact head2221_37
theorem block2221_38_0_13 : part kit data 2 2 1 [18, 72] (win p22_38 0 13) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_38 : [[18, 72]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_38) (n:=13) (by decide +kernel) block2221_38_0_13) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_38Unit : (win reps2 38 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 38 1 = [[18, 72]] by decide +kernel]
  exact head2221_38
theorem block2221_39_0_16 : part kit data 2 2 1 [18, 129] (win p22_39 0 16) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_39 : [[18, 129]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_39) (n:=16) (by decide +kernel) block2221_39_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_39Unit : (win reps2 39 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 39 1 = [[18, 129]] by decide +kernel]
  exact head2221_39

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY11

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY11
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_40_0_15 : part kit data 2 2 1 [18, 136] (win p22_40 0 15) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_40 : [[18, 136]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_40) (n:=15) (by decide +kernel) block2221_40_0_15) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_40Unit : (win reps2 40 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 40 1 = [[18, 136]] by decide +kernel]
  exact head2221_40
theorem block2221_41_0_13 : part kit data 2 2 1 [18, 257] (win p22_41 0 13) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_41 : [[18, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_41) (n:=13) (by decide +kernel) block2221_41_0_13) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_41Unit : (win reps2 41 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 41 1 = [[18, 257]] by decide +kernel]
  exact head2221_41
theorem block2221_42_0_13 : part kit data 2 2 1 [18, 260] (win p22_42 0 13) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_42 : [[18, 260]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_42) (n:=13) (by decide +kernel) block2221_42_0_13) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_42Unit : (win reps2 42 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 42 1 = [[18, 260]] by decide +kernel]
  exact head2221_42
theorem block2221_43_0_14 : part kit data 2 2 1 [24, 36] (win p22_43 0 14) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_43 : [[24, 36]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_43) (n:=14) (by decide +kernel) block2221_43_0_14) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_43Unit : (win reps2 43 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 43 1 = [[24, 36]] by decide +kernel]
  exact head2221_43
theorem block2221_44_0_14 : part kit data 2 2 1 [24, 65] (win p22_44 0 14) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_44 : [[24, 65]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_44) (n:=14) (by decide +kernel) block2221_44_0_14) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_44Unit : (win reps2 44 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 44 1 = [[24, 65]] by decide +kernel]
  exact head2221_44
theorem block2221_45_0_16 : part kit data 2 2 1 [24, 66] (win p22_45 0 16) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_45 : [[24, 66]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_45) (n:=16) (by decide +kernel) block2221_45_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_45Unit : (win reps2 45 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 45 1 = [[24, 66]] by decide +kernel]
  exact head2221_45
theorem block2221_46_0_15 : part kit data 2 2 1 [24, 68] (win p22_46 0 15) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_46 : [[24, 68]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_46) (n:=15) (by decide +kernel) block2221_46_0_15) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_46Unit : (win reps2 46 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 46 1 = [[24, 68]] by decide +kernel]
  exact head2221_46
theorem block2221_47_0_15 : part kit data 2 2 1 [24, 129] (win p22_47 0 15) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_47 : [[24, 129]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_47) (n:=15) (by decide +kernel) block2221_47_0_15) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_47Unit : (win reps2 47 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 47 1 = [[24, 129]] by decide +kernel]
  exact head2221_47

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY11

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY11
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_48_0_14 : part kit data 2 2 1 [24, 257] (win p22_48 0 14) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_48 : [[24, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_48) (n:=14) (by decide +kernel) block2221_48_0_14) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_48Unit : (win reps2 48 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 48 1 = [[24, 257]] by decide +kernel]
  exact head2221_48
theorem block2221_49_0_16 : part kit data 2 2 1 [24, 260] (win p22_49 0 16) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_49 : [[24, 260]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_49) (n:=16) (by decide +kernel) block2221_49_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_49Unit : (win reps2 49 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 49 1 = [[24, 260]] by decide +kernel]
  exact head2221_49
theorem block2221_50_0_15 : part kit data 2 2 1 [48, 65] (win p22_50 0 15) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_50 : [[48, 65]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_50) (n:=15) (by decide +kernel) block2221_50_0_15) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_50Unit : (win reps2 50 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 50 1 = [[48, 65]] by decide +kernel]
  exact head2221_50
theorem block2221_51_0_13 : part kit data 2 2 1 [48, 66] (win p22_51 0 13) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_51 : [[48, 66]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_51) (n:=13) (by decide +kernel) block2221_51_0_13) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_51Unit : (win reps2 51 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 51 1 = [[48, 66]] by decide +kernel]
  exact head2221_51
theorem block2221_52_0_13 : part kit data 2 2 1 [48, 68] (win p22_52 0 13) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_52 : [[48, 68]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_52) (n:=13) (by decide +kernel) block2221_52_0_13) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_52Unit : (win reps2 52 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 52 1 = [[48, 68]] by decide +kernel]
  exact head2221_52
theorem block2221_53_0_14 : part kit data 2 2 1 [48, 129] (win p22_53 0 14) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_53 : [[48, 129]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_53) (n:=14) (by decide +kernel) block2221_53_0_14) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_53Unit : (win reps2 53 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 53 1 = [[48, 129]] by decide +kernel]
  exact head2221_53
theorem block2221_54_0_14 : part kit data 2 2 1 [48, 136] (win p22_54 0 14) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_54 : [[48, 136]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_54) (n:=14) (by decide +kernel) block2221_54_0_14) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_54Unit : (win reps2 54 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 54 1 = [[48, 136]] by decide +kernel]
  exact head2221_54
theorem block2221_55_0_14 : part kit data 2 2 1 [65, 136] (win p22_55 0 14) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_55 : [[65, 136]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_55) (n:=14) (by decide +kernel) block2221_55_0_14) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_55Unit : (win reps2 55 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 55 1 = [[65, 136]] by decide +kernel]
  exact head2221_55

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY11

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY11
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_56_0_15 : part kit data 2 2 1 [66, 129] (win p22_56 0 15) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_56 : [[66, 129]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_56) (n:=15) (by decide +kernel) block2221_56_0_15) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_56Unit : (win reps2 56 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 56 1 = [[66, 129]] by decide +kernel]
  exact head2221_56
theorem block2221_57_0_15 : part kit data 2 2 1 [66, 136] (win p22_57 0 15) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_57 : [[66, 136]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_57) (n:=15) (by decide +kernel) block2221_57_0_15) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_57Unit : (win reps2 57 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 57 1 = [[66, 136]] by decide +kernel]
  exact head2221_57
theorem block2221_58_0_15 : part kit data 2 2 1 [68, 129] (win p22_58 0 15) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_58 : [[68, 129]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_58) (n:=15) (by decide +kernel) block2221_58_0_15) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_58Unit : (win reps2 58 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 58 1 = [[68, 129]] by decide +kernel]
  exact head2221_58
theorem block2221_59_0_15 : part kit data 2 2 1 [68, 136] (win p22_59 0 15) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_59 : [[68, 136]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_59) (n:=15) (by decide +kernel) block2221_59_0_15) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_59Unit : (win reps2 59 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 59 1 = [[68, 136]] by decide +kernel]
  exact head2221_59
theorem block2221_60_0_14 : part kit data 2 2 1 [68, 257] (win p22_60 0 14) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_60 : [[68, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_60) (n:=14) (by decide +kernel) block2221_60_0_14) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_60Unit : (win reps2 60 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 60 1 = [[68, 257]] by decide +kernel]
  exact head2221_60
theorem block2221_61_0_16 : part kit data 2 2 1 [129, 260] (win p22_61 0 16) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_61 : [[129, 260]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_61) (n:=16) (by decide +kernel) block2221_61_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_61Unit : (win reps2 61 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 61 1 = [[129, 260]] by decide +kernel]
  exact head2221_61
theorem block2221_62_0_14 : part kit data 2 2 1 [136, 260] (win p22_62 0 14) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_62 : [[136, 260]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_62) (n:=14) (by decide +kernel) block2221_62_0_14) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_62Unit : (win reps2 62 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 62 1 = [[136, 260]] by decide +kernel]
  exact head2221_62

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY11

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY11
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book2221Join_1_3 : (win reps2 1 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head2221_1Unit head2221_2Unit
theorem book2221Join_0_3 : (win reps2 0 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head2221_0Unit book2221Join_1_3
theorem book2221Join_3_5 : (win reps2 3 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=3) (n:=1) (m:=1) head2221_3Unit head2221_4Unit
theorem book2221Join_5_7 : (win reps2 5 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=5) (n:=1) (m:=1) head2221_5Unit head2221_6Unit
theorem book2221Join_3_7 : (win reps2 3 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=3) (n:=2) (m:=2) book2221Join_3_5 book2221Join_5_7
theorem book2221Join_0_7 : (win reps2 0 7).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=3) (m:=4) book2221Join_0_3 book2221Join_3_7
theorem book2221Join_7_9 : (win reps2 7 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=7) (n:=1) (m:=1) head2221_7Unit head2221_8Unit
theorem book2221Join_9_11 : (win reps2 9 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=9) (n:=1) (m:=1) head2221_9Unit head2221_10Unit
theorem book2221Join_7_11 : (win reps2 7 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=7) (n:=2) (m:=2) book2221Join_7_9 book2221Join_9_11
theorem book2221Join_11_13 : (win reps2 11 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=11) (n:=1) (m:=1) head2221_11Unit head2221_12Unit
theorem book2221Join_13_15 : (win reps2 13 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=13) (n:=1) (m:=1) head2221_13Unit head2221_14Unit
theorem book2221Join_11_15 : (win reps2 11 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=11) (n:=2) (m:=2) book2221Join_11_13 book2221Join_13_15
theorem book2221Join_7_15 : (win reps2 7 8).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=7) (n:=4) (m:=4) book2221Join_7_11 book2221Join_11_15
theorem book2221Join_0_15 : (win reps2 0 15).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=7) (m:=8) book2221Join_0_7 book2221Join_7_15
theorem book2221Join_15_17 : (win reps2 15 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=15) (n:=1) (m:=1) head2221_15Unit head2221_16Unit
theorem book2221Join_17_19 : (win reps2 17 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=17) (n:=1) (m:=1) head2221_17Unit head2221_18Unit
theorem book2221Join_15_19 : (win reps2 15 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=15) (n:=2) (m:=2) book2221Join_15_17 book2221Join_17_19
theorem book2221Join_19_21 : (win reps2 19 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=19) (n:=1) (m:=1) head2221_19Unit head2221_20Unit
theorem book2221Join_21_23 : (win reps2 21 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=21) (n:=1) (m:=1) head2221_21Unit head2221_22Unit
theorem book2221Join_19_23 : (win reps2 19 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=19) (n:=2) (m:=2) book2221Join_19_21 book2221Join_21_23
theorem book2221Join_15_23 : (win reps2 15 8).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=15) (n:=4) (m:=4) book2221Join_15_19 book2221Join_19_23
theorem book2221Join_23_25 : (win reps2 23 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=23) (n:=1) (m:=1) head2221_23Unit head2221_24Unit
theorem book2221Join_25_27 : (win reps2 25 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=25) (n:=1) (m:=1) head2221_25Unit head2221_26Unit
theorem book2221Join_23_27 : (win reps2 23 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=23) (n:=2) (m:=2) book2221Join_23_25 book2221Join_25_27
theorem book2221Join_27_29 : (win reps2 27 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=27) (n:=1) (m:=1) head2221_27Unit head2221_28Unit
theorem book2221Join_29_31 : (win reps2 29 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=29) (n:=1) (m:=1) head2221_29Unit head2221_30Unit
theorem book2221Join_27_31 : (win reps2 27 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=27) (n:=2) (m:=2) book2221Join_27_29 book2221Join_29_31
theorem book2221Join_23_31 : (win reps2 23 8).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=23) (n:=4) (m:=4) book2221Join_23_27 book2221Join_27_31
theorem book2221Join_15_31 : (win reps2 15 16).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=15) (n:=8) (m:=8) book2221Join_15_23 book2221Join_23_31
theorem book2221Join_0_31 : (win reps2 0 31).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=15) (m:=16) book2221Join_0_15 book2221Join_15_31
theorem book2221Join_31_33 : (win reps2 31 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=31) (n:=1) (m:=1) head2221_31Unit head2221_32Unit
theorem book2221Join_33_35 : (win reps2 33 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=33) (n:=1) (m:=1) head2221_33Unit head2221_34Unit
theorem book2221Join_31_35 : (win reps2 31 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=31) (n:=2) (m:=2) book2221Join_31_33 book2221Join_33_35
theorem book2221Join_35_37 : (win reps2 35 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=35) (n:=1) (m:=1) head2221_35Unit head2221_36Unit
theorem book2221Join_37_39 : (win reps2 37 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=37) (n:=1) (m:=1) head2221_37Unit head2221_38Unit
theorem book2221Join_35_39 : (win reps2 35 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=35) (n:=2) (m:=2) book2221Join_35_37 book2221Join_37_39
theorem book2221Join_31_39 : (win reps2 31 8).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=31) (n:=4) (m:=4) book2221Join_31_35 book2221Join_35_39
theorem book2221Join_39_41 : (win reps2 39 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=39) (n:=1) (m:=1) head2221_39Unit head2221_40Unit
theorem book2221Join_41_43 : (win reps2 41 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=41) (n:=1) (m:=1) head2221_41Unit head2221_42Unit
theorem book2221Join_39_43 : (win reps2 39 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=39) (n:=2) (m:=2) book2221Join_39_41 book2221Join_41_43
theorem book2221Join_43_45 : (win reps2 43 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=43) (n:=1) (m:=1) head2221_43Unit head2221_44Unit
theorem book2221Join_45_47 : (win reps2 45 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=45) (n:=1) (m:=1) head2221_45Unit head2221_46Unit
theorem book2221Join_43_47 : (win reps2 43 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=43) (n:=2) (m:=2) book2221Join_43_45 book2221Join_45_47
theorem book2221Join_39_47 : (win reps2 39 8).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=39) (n:=4) (m:=4) book2221Join_39_43 book2221Join_43_47
theorem book2221Join_31_47 : (win reps2 31 16).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=31) (n:=8) (m:=8) book2221Join_31_39 book2221Join_39_47
theorem book2221Join_47_49 : (win reps2 47 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=47) (n:=1) (m:=1) head2221_47Unit head2221_48Unit
theorem book2221Join_49_51 : (win reps2 49 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=49) (n:=1) (m:=1) head2221_49Unit head2221_50Unit
theorem book2221Join_47_51 : (win reps2 47 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=47) (n:=2) (m:=2) book2221Join_47_49 book2221Join_49_51
theorem book2221Join_51_53 : (win reps2 51 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=51) (n:=1) (m:=1) head2221_51Unit head2221_52Unit
theorem book2221Join_53_55 : (win reps2 53 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=53) (n:=1) (m:=1) head2221_53Unit head2221_54Unit
theorem book2221Join_51_55 : (win reps2 51 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=51) (n:=2) (m:=2) book2221Join_51_53 book2221Join_53_55
theorem book2221Join_47_55 : (win reps2 47 8).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=47) (n:=4) (m:=4) book2221Join_47_51 book2221Join_51_55
theorem book2221Join_55_57 : (win reps2 55 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=55) (n:=1) (m:=1) head2221_55Unit head2221_56Unit
theorem book2221Join_57_59 : (win reps2 57 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=57) (n:=1) (m:=1) head2221_57Unit head2221_58Unit
theorem book2221Join_55_59 : (win reps2 55 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=55) (n:=2) (m:=2) book2221Join_55_57 book2221Join_57_59
theorem book2221Join_59_61 : (win reps2 59 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=59) (n:=1) (m:=1) head2221_59Unit head2221_60Unit
theorem book2221Join_61_63 : (win reps2 61 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=61) (n:=1) (m:=1) head2221_61Unit head2221_62Unit
theorem book2221Join_59_63 : (win reps2 59 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=59) (n:=2) (m:=2) book2221Join_59_61 book2221Join_61_63
theorem book2221Join_55_63 : (win reps2 55 8).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=55) (n:=4) (m:=4) book2221Join_55_59 book2221Join_59_63
theorem book2221Join_47_63 : (win reps2 47 16).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=47) (n:=8) (m:=8) book2221Join_47_55 book2221Join_55_63
theorem book2221Join_31_63 : (win reps2 31 32).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=31) (n:=16) (m:=16) book2221Join_31_47 book2221Join_47_63
theorem book2221Join_0_63 : (win reps2 0 63).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=31) (m:=32) book2221Join_0_31 book2221Join_31_63
theorem book2221 : (kit.heads 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  endAll (xs:=reps2) (n:=63) (by decide +kernel) book2221Join_0_63

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY11

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY11
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem allBook : Book kit data bundle :=
  dispatch kit data bundle book4300 book4210 book4111 book3310 book3220 book3211 book2221
theorem allPending : kit.Pending bundle := pending kit data bundle allFacts allBook

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY11

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY11
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem cellInput : OddFive.Cells.CellsOK kit := OddFive.Cells.Y11.asCells (K:=kit) (by decide +kernel)

theorem assembled : ∃ K : Slim.Kit roots, OddFive.Cells.CellsOK K ∧ K.Checked := by
  refine ⟨kit,cellInput,?_⟩
  intro a b c d hs q hq
  exact ⟨kit.lookup bundle a b q, allPending a b c d hs q hq⟩

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY11
