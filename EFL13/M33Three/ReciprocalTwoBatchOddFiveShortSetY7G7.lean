module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY7G0
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY7G3
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_0_0_15 : part kit data 2 2 1 [3, 20] (win p22_0 0 15) 166153499473114484112975882534518783 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_0_15_16 : part kit data 2 2 1 [3, 20] (win p22_0 15 1) 31812979589525907489416628981465151 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_0Join_0_16 : part kit data 2 2 1 [3, 20] (win p22_0 0 16) 166153499473114484112975882535043071 = true :=
  splitPart (i:=0) (n:=15) (m:=1) block2221_0_0_15 block2221_0_15_16 (by decide +kernel)
theorem head2221_0 : [[3, 20]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_0) (n:=16) (by decide +kernel) block2221_0Join_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_0Unit : (win reps2 0 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 0 1 = [[3, 20]] by decide +kernel]
  exact head2221_0
theorem block2221_1_0_14 : part kit data 2 2 1 [5, 10] (win p22_1 0 14) 160879736254054149041290235283505151 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_1_14_19 : part kit data 2 2 1 [5, 10] (win p22_1 14 5) 5284142108350478464287740831226079 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_1Join_0_19 : part kit data 2 2 1 [5, 10] (win p22_1 0 19) 166153499473114484112975882535043071 = true :=
  splitPart (i:=0) (n:=14) (m:=5) block2221_1_0_14 block2221_1_14_19 (by decide +kernel)
theorem head2221_1 : [[5, 10]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_1) (n:=19) (by decide +kernel) block2221_1Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_1Unit : (win reps2 1 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 1 1 = [[5, 10]] by decide +kernel]
  exact head2221_1
theorem block2221_2_0_14 : part kit data 2 2 1 [5, 18] (win p22_2 0 14) 163553820435782976662775407581331455 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_2_14_22 : part kit data 2 2 1 [5, 18] (win p22_2 14 8) 49573740917352427666525612781097145 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_2Join_0_22 : part kit data 2 2 1 [5, 18] (win p22_2 0 22) 166153499473114484112975882535043071 = true :=
  splitPart (i:=0) (n:=14) (m:=8) block2221_2_0_14 block2221_2_14_22 (by decide +kernel)
theorem head2221_2 : [[5, 18]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_2) (n:=22) (by decide +kernel) block2221_2Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_2Unit : (win reps2 2 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 2 1 = [[5, 18]] by decide +kernel]
  exact head2221_2
theorem block2221_3_0_14 : part kit data 2 2 1 [5, 66] (win p22_3 0 14) 158362518883507323301550004205256447 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_3_14_19 : part kit data 2 2 1 [5, 66] (win p22_3 14 5) 144303562671868031436683893105255231 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_3Join_0_19 : part kit data 2 2 1 [5, 66] (win p22_3 0 19) 166153499473114484112975882535043071 = true :=
  splitPart (i:=0) (n:=14) (m:=5) block2221_3_0_14 block2221_3_14_19 (by decide +kernel)
theorem head2221_3 : [[5, 66]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_3) (n:=19) (by decide +kernel) block2221_3Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_3Unit : (win reps2 3 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 3 1 = [[5, 66]] by decide +kernel]
  exact head2221_3
theorem block2221_4_0_15 : part kit data 2 2 1 [5, 72] (win p22_4 0 15) 166153499473093233463222426991591423 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_4_15_18 : part kit data 2 2 1 [5, 72] (win p22_4 15 3) 22087558924569644017411181272139293 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_4Join_0_18 : part kit data 2 2 1 [5, 72] (win p22_4 0 18) 166153499473114484112975882535043071 = true :=
  splitPart (i:=0) (n:=15) (m:=3) block2221_4_0_15 block2221_4_15_18 (by decide +kernel)
theorem head2221_4 : [[5, 72]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_4) (n:=18) (by decide +kernel) block2221_4Join_0_18) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_4Unit : (win reps2 4 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 4 1 = [[5, 72]] by decide +kernel]
  exact head2221_4
theorem block2221_5_0_14 : part kit data 2 2 1 [5, 96] (win p22_5 0 14) 166153420244951966965190857945251583 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_5_14_18 : part kit data 2 2 1 [5, 96] (win p22_5 14 4) 10922156802184572314516310569535805 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_5Join_0_18 : part kit data 2 2 1 [5, 96] (win p22_5 0 18) 166153499473114484112975882535043071 = true :=
  splitPart (i:=0) (n:=14) (m:=4) block2221_5_0_14 block2221_5_14_18 (by decide +kernel)
theorem head2221_5 : [[5, 96]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_5) (n:=18) (by decide +kernel) block2221_5Join_0_18) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_5Unit : (win reps2 5 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 5 1 = [[5, 96]] by decide +kernel]
  exact head2221_5
theorem block2221_6_0_15 : part kit data 2 2 1 [5, 258] (win p22_6 0 15) 166153474714304253672333726762139647 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6_15_18 : part kit data 2 2 1 [5, 258] (win p22_6 15 3) 84455978348491528417129834471261823 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6Join_0_18 : part kit data 2 2 1 [5, 258] (win p22_6 0 18) 166153499473114484112975882535043071 = true :=
  splitPart (i:=0) (n:=15) (m:=3) block2221_6_0_15 block2221_6_15_18 (by decide +kernel)
theorem head2221_6 : [[5, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_6) (n:=18) (by decide +kernel) block2221_6Join_0_18) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_6Unit : (win reps2 6 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 6 1 = [[5, 258]] by decide +kernel]
  exact head2221_6
theorem block2221_7_0_15 : part kit data 2 2 1 [20, 72] (win p22_7 0 15) 166153494521203211244002954291707903 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_7_15_16 : part kit data 2 2 1 [20, 72] (win p22_7 15 1) 11414131305833971932565294022673 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_7Join_0_16 : part kit data 2 2 1 [20, 72] (win p22_7 0 16) 166153499473114484112975882535043071 = true :=
  splitPart (i:=0) (n:=15) (m:=1) block2221_7_0_15 block2221_7_15_16 (by decide +kernel)
theorem head2221_7 : [[20, 72]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_7) (n:=16) (by decide +kernel) block2221_7Join_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_7Unit : (win reps2 7 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 7 1 = [[20, 72]] by decide +kernel]
  exact head2221_7

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY7

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_8_0_16 : part kit data 2 2 1 [20, 96] (win p22_8 0 16) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_8 : [[20, 96]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_8) (n:=16) (by decide +kernel) block2221_8_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_8Unit : (win reps2 8 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 8 1 = [[20, 96]] by decide +kernel]
  exact head2221_8
theorem block2221_9_0_15 : part kit data 2 2 1 [20, 257] (win p22_9 0 15) 166153341016638339838693730735291391 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_9_15_18 : part kit data 2 2 1 [20, 257] (win p22_9 15 3) 126592822683465453612227352249566271 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_9Join_0_18 : part kit data 2 2 1 [20, 257] (win p22_9 0 18) 166153499473114484112975882535043071 = true :=
  splitPart (i:=0) (n:=15) (m:=3) block2221_9_0_15 block2221_9_15_18 (by decide +kernel)
theorem head2221_9 : [[20, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_9) (n:=18) (by decide +kernel) block2221_9Join_0_18) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_9Unit : (win reps2 9 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 9 1 = [[20, 257]] by decide +kernel]
  exact head2221_9

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY7

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY7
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
theorem book2221 : (kit.heads 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  endAll (xs:=reps2) (n:=10) (by decide +kernel) book2221Join_0_10

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY7
