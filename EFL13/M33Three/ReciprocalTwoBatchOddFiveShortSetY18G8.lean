module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY18G0
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY18G2
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY18G7
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY18
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_8_0_15 : part kit data 2 2 1 [12, 129] (win p22_8 0 15) 164835141511760264868823044940290814 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_8_15_26 : part kit data 2 2 1 [12, 129] (win p22_8 15 11) 94862123624339598333202792181495051 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_8Join_0_26 : part kit data 2 2 1 [12, 129] (win p22_8 0 26) 166153499473114484112975882535043071 = true :=
  splitPart (i:=0) (n:=15) (m:=11) block2221_8_0_15 block2221_8_15_26 (by decide +kernel)
theorem head2221_8 : [[12, 129]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_8) (n:=26) (by decide +kernel) block2221_8Join_0_26) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_8Unit : (win reps2 8 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 8 1 = [[12, 129]] by decide +kernel]
  exact head2221_8
theorem block2221_9_0_13 : part kit data 2 2 1 [33, 66] (win p22_9 0 13) 145240590990350680713097730706071295 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_9_13_26 : part kit data 2 2 1 [33, 66] (win p22_9 13 13) 105133712903263738238246998783754105 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_9Join_0_26 : part kit data 2 2 1 [33, 66] (win p22_9 0 26) 166153499473114484112975882535043071 = true :=
  splitPart (i:=0) (n:=13) (m:=13) block2221_9_0_13 block2221_9_13_26 (by decide +kernel)
theorem head2221_9 : [[33, 66]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_9) (n:=26) (by decide +kernel) block2221_9Join_0_26) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_9Unit : (win reps2 9 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 9 1 = [[33, 66]] by decide +kernel]
  exact head2221_9
theorem block2221_10_0_15 : part kit data 2 2 1 [33, 68] (win p22_10 0 15) 163395071340815214437480925207985662 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_10_15_21 : part kit data 2 2 1 [33, 68] (win p22_10 15 6) 7950731343154889246856033786516223 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_10Join_0_21 : part kit data 2 2 1 [33, 68] (win p22_10 0 21) 166153499473114484112975882535043071 = true :=
  splitPart (i:=0) (n:=15) (m:=6) block2221_10_0_15 block2221_10_15_21 (by decide +kernel)
theorem head2221_10 : [[33, 68]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_10) (n:=21) (by decide +kernel) block2221_10Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_10Unit : (win reps2 10 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 10 1 = [[33, 68]] by decide +kernel]
  exact head2221_10
theorem block2221_11_0_15 : part kit data 2 2 1 [33, 80] (win p22_11 0 15) 164855384928637483532991735558569975 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_11_15_22 : part kit data 2 2 1 [33, 80] (win p22_11 15 7) 136298467012068045872871113544317965 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_11Join_0_22 : part kit data 2 2 1 [33, 80] (win p22_11 0 22) 166153499473114484112975882535043071 = true :=
  splitPart (i:=0) (n:=15) (m:=7) block2221_11_0_15 block2221_11_15_22 (by decide +kernel)
theorem head2221_11 : [[33, 80]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_11) (n:=22) (by decide +kernel) block2221_11Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_11Unit : (win reps2 11 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 11 1 = [[33, 80]] by decide +kernel]
  exact head2221_11
theorem block2221_12_0_14 : part kit data 2 2 1 [40, 68] (win p22_12 0 14) 166153024025540330785786402638396415 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_12_14_19 : part kit data 2 2 1 [40, 68] (win p22_12 14 5) 43298356781454940878541276295201847 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_12Join_0_19 : part kit data 2 2 1 [40, 68] (win p22_12 0 19) 166153499473114484112975882535043071 = true :=
  splitPart (i:=0) (n:=14) (m:=5) block2221_12_0_14 block2221_12_14_19 (by decide +kernel)
theorem head2221_12 : [[40, 68]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_12) (n:=19) (by decide +kernel) block2221_12Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_12Unit : (win reps2 12 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 12 1 = [[40, 68]] by decide +kernel]
  exact head2221_12
theorem block2221_13_0_15 : part kit data 2 2 1 [40, 80] (win p22_13 0 15) 166133216906048230598184830368677887 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_13_15_18 : part kit data 2 2 1 [40, 80] (win p22_13 15 3) 20351911051709333511148102991872 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_13Join_0_18 : part kit data 2 2 1 [40, 80] (win p22_13 0 18) 166153499473114484112975882535043071 = true :=
  splitPart (i:=0) (n:=15) (m:=3) block2221_13_0_15 block2221_13_15_18 (by decide +kernel)
theorem head2221_13 : [[40, 80]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_13) (n:=18) (by decide +kernel) block2221_13Join_0_18) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_13Unit : (win reps2 13 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 13 1 = [[40, 80]] by decide +kernel]
  exact head2221_13

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY18

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY18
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
theorem book2221Join_8_10 : (win reps2 8 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=8) (n:=1) (m:=1) head2221_8Unit head2221_9Unit
theorem book2221Join_7_10 : (win reps2 7 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=7) (n:=1) (m:=2) head2221_7Unit book2221Join_8_10
theorem book2221Join_10_12 : (win reps2 10 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=10) (n:=1) (m:=1) head2221_10Unit head2221_11Unit
theorem book2221Join_12_14 : (win reps2 12 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=12) (n:=1) (m:=1) head2221_12Unit head2221_13Unit
theorem book2221Join_10_14 : (win reps2 10 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=10) (n:=2) (m:=2) book2221Join_10_12 book2221Join_12_14
theorem book2221Join_7_14 : (win reps2 7 7).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=7) (n:=3) (m:=4) book2221Join_7_10 book2221Join_10_14
theorem book2221Join_0_14 : (win reps2 0 14).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=7) (m:=7) book2221Join_0_7 book2221Join_7_14
theorem book2221 : (kit.heads 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  endAll (xs:=reps2) (n:=14) (by decide +kernel) book2221Join_0_14

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY18
