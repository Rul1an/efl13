module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY18G0
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY18G2
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY18
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_0_0_15 : part kit data 2 2 1 [5, 10] (win p22_0 0 15) 166153499470629038991773434449493749 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_0_15_19 : part kit data 2 2 1 [5, 10] (win p22_0 15 4) 83076750359297192851240279639335183 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_0Join_0_19 : part kit data 2 2 1 [5, 10] (win p22_0 0 19) 166153499473114484112975882535043071 = true :=
  splitPart (i:=0) (n:=15) (m:=4) block2221_0_0_15 block2221_0_15_19 (by decide +kernel)
theorem head2221_0 : [[5, 10]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_0) (n:=19) (by decide +kernel) block2221_0Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_0Unit : (win reps2 0 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 0 1 = [[5, 10]] by decide +kernel]
  exact head2221_0
theorem block2221_1_0_15 : part kit data 2 2 1 [5, 24] (win p22_1 0 15) 165788416086647549904154076133390271 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_1_15_24 : part kit data 2 2 1 [5, 24] (win p22_1 15 9) 47108517076093115936386147364083943 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_1Join_0_24 : part kit data 2 2 1 [5, 24] (win p22_1 0 24) 166153499473114484112975882535043071 = true :=
  splitPart (i:=0) (n:=15) (m:=9) block2221_1_0_15 block2221_1_15_24 (by decide +kernel)
theorem head2221_1 : [[5, 24]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_1) (n:=24) (by decide +kernel) block2221_1Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_1Unit : (win reps2 1 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 1 1 = [[5, 24]] by decide +kernel]
  exact head2221_1
theorem block2221_2_0_15 : part kit data 2 2 1 [5, 34] (win p22_2 0 15) 166153499463427563844172462881232895 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_2_15_21 : part kit data 2 2 1 [5, 34] (win p22_2 15 6) 84421094697185207447548936732097052 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_2Join_0_21 : part kit data 2 2 1 [5, 34] (win p22_2 0 21) 166153499473114484112975882535043071 = true :=
  splitPart (i:=0) (n:=15) (m:=6) block2221_2_0_15 block2221_2_15_21 (by decide +kernel)
theorem head2221_2 : [[5, 34]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_2) (n:=21) (by decide +kernel) block2221_2Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_2Unit : (win reps2 2 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 2 1 = [[5, 34]] by decide +kernel]
  exact head2221_2
theorem block2221_3_0_15 : part kit data 2 2 1 [5, 40] (win p22_3 0 15) 165788416100239230913699187131416575 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_3_15_19 : part kit data 2 2 1 [5, 40] (win p22_3 15 4) 365099775883007504966023219527868 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_3Join_0_19 : part kit data 2 2 1 [5, 40] (win p22_3 0 19) 166153499473114484112975882535043071 = true :=
  splitPart (i:=0) (n:=15) (m:=4) block2221_3_0_15 block2221_3_15_19 (by decide +kernel)
theorem head2221_3 : [[5, 40]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_3) (n:=19) (by decide +kernel) block2221_3Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_3Unit : (win reps2 3 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 3 1 = [[5, 40]] by decide +kernel]
  exact head2221_3
theorem block2221_4_0_15 : part kit data 2 2 1 [5, 66] (win p22_4 0 15) 166112934622474403153603173130632831 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_4_15_23 : part kit data 2 2 1 [5, 66] (win p22_4 15 8) 21636587756526092348218576643106801 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_4Join_0_23 : part kit data 2 2 1 [5, 66] (win p22_4 0 23) 166153499473114484112975882535043071 = true :=
  splitPart (i:=0) (n:=15) (m:=8) block2221_4_0_15 block2221_4_15_23 (by decide +kernel)
theorem head2221_4 : [[5, 66]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_4) (n:=23) (by decide +kernel) block2221_4Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_4Unit : (win reps2 4 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 4 1 = [[5, 66]] by decide +kernel]
  exact head2221_4
theorem block2221_5_0_15 : part kit data 2 2 1 [5, 80] (win p22_5 0 15) 165626156204396791021185480213135295 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_5_15_21 : part kit data 2 2 1 [5, 80] (win p22_5 15 6) 94086298526858232037388665791762937 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_5Join_0_21 : part kit data 2 2 1 [5, 80] (win p22_5 0 21) 166153499473114484112975882535043071 = true :=
  splitPart (i:=0) (n:=15) (m:=6) block2221_5_0_15 block2221_5_15_21 (by decide +kernel)
theorem head2221_5 : [[5, 80]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_5) (n:=21) (by decide +kernel) block2221_5Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_5Unit : (win reps2 5 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 5 1 = [[5, 80]] by decide +kernel]
  exact head2221_5
theorem block2221_6_0_14 : part kit data 2 2 1 [12, 33] (win p22_6 0 14) 166092493766200763286267715374808059 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6_14_24 : part kit data 2 2 1 [12, 33] (win p22_6 14 10) 5258373869348781658693020212581956 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6Join_0_24 : part kit data 2 2 1 [12, 33] (win p22_6 0 24) 166153499473114484112975882535043071 = true :=
  splitPart (i:=0) (n:=14) (m:=10) block2221_6_0_14 block2221_6_14_24 (by decide +kernel)
theorem head2221_6 : [[12, 33]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_6) (n:=24) (by decide +kernel) block2221_6Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_6Unit : (win reps2 6 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 6 1 = [[12, 33]] by decide +kernel]
  exact head2221_6
theorem block2221_7_0_15 : part kit data 2 2 1 [12, 48] (win p22_7 0 15) 166132899993647144486418338396760054 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_7_15_23 : part kit data 2 2 1 [12, 48] (win p22_7 15 8) 93661315552039584153853750799243311 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_7Join_0_23 : part kit data 2 2 1 [12, 48] (win p22_7 0 23) 166153499473114484112975882535043071 = true :=
  splitPart (i:=0) (n:=15) (m:=8) block2221_7_0_15 block2221_7_15_23 (by decide +kernel)
theorem head2221_7 : [[12, 48]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_7) (n:=23) (by decide +kernel) block2221_7Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_7Unit : (win reps2 7 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 7 1 = [[12, 48]] by decide +kernel]
  exact head2221_7

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY18
