module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY9G0
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY9G2
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY9
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_0_0_15 : part kit data 2 2 1 [5, 10] (win p22_0 0 15) 42449297767528153626819293294454898171 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_0_15_22 : part kit data 2 2 1 [5, 10] (win p22_0 15 7) 16280833242730153091237341268933944189 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_0Join_0_22 : part kit data 2 2 1 [5, 10] (win p22_0 0 22) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=15) (m:=7) block2221_0_0_15 block2221_0_15_22 (by decide +kernel)
theorem head2221_0 : [[5, 10]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_0) (n:=22) (by decide +kernel) block2221_0Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_0Unit : (win reps2 0 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 0 1 = [[5, 10]] by decide +kernel]
  exact head2221_0
theorem block2221_1_0_15 : part kit data 2 2 1 [5, 18] (win p22_1 0 15) 35804050813714291078281697965463567359 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_1_15_23 : part kit data 2 2 1 [5, 18] (win p22_1 15 8) 39310548792326520956420556226763441610 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_1Join_0_23 : part kit data 2 2 1 [5, 18] (win p22_1 0 23) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=15) (m:=8) block2221_1_0_15 block2221_1_15_23 (by decide +kernel)
theorem head2221_1 : [[5, 18]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_1) (n:=23) (by decide +kernel) block2221_1Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_1Unit : (win reps2 1 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 1 1 = [[5, 18]] by decide +kernel]
  exact head2221_1
theorem block2221_2_0_15 : part kit data 2 2 1 [5, 34] (win p22_2 0 15) 42431449915547235667794767114222960638 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_2_15_23 : part kit data 2 2 1 [5, 34] (win p22_2 15 8) 31024049922315814441382703718537367887 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_2Join_0_23 : part kit data 2 2 1 [5, 34] (win p22_2 0 23) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=15) (m:=8) block2221_2_0_15 block2221_2_15_23 (by decide +kernel)
theorem head2221_2 : [[5, 34]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_2) (n:=23) (by decide +kernel) block2221_2Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_2Unit : (win reps2 2 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 2 1 = [[5, 34]] by decide +kernel]
  exact head2221_2
theorem block2221_3_0_14 : part kit data 2 2 1 [5, 40] (win p22_3 0 14) 42514202159129503071737848475188918271 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_3_14_20 : part kit data 2 2 1 [5, 40] (win p22_3 14 6) 37421933848024803663730068662607228251 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_3Join_0_20 : part kit data 2 2 1 [5, 40] (win p22_3 0 20) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=14) (m:=6) block2221_3_0_14 block2221_3_14_20 (by decide +kernel)
theorem head2221_3 : [[5, 40]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_3) (n:=20) (by decide +kernel) block2221_3Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_3Unit : (win reps2 3 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 3 1 = [[5, 40]] by decide +kernel]
  exact head2221_3
theorem block2221_4_0_15 : part kit data 2 2 1 [5, 48] (win p22_4 0 15) 42452219085650240107350546457108086783 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_4_15_21 : part kit data 2 2 1 [5, 48] (win p22_4 15 6) 28169258162630095716507319450571178331 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_4Join_0_21 : part kit data 2 2 1 [5, 48] (win p22_4 0 21) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=15) (m:=6) block2221_4_0_15 block2221_4_15_21 (by decide +kernel)
theorem head2221_4 : [[5, 48]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_4) (n:=21) (by decide +kernel) block2221_4Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_4Unit : (win reps2 4 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 4 1 = [[5, 48]] by decide +kernel]
  exact head2221_4
theorem block2221_5_0_15 : part kit data 2 2 1 [5, 264] (win p22_5 0 15) 42452219105476323382311624291251126271 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_5_15_22 : part kit data 2 2 1 [5, 264] (win p22_5 15 7) 35490718443472716154437572958655349571 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_5Join_0_22 : part kit data 2 2 1 [5, 264] (win p22_5 0 22) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=15) (m:=7) block2221_5_0_15 block2221_5_15_22 (by decide +kernel)
theorem head2221_5 : [[5, 264]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_5) (n:=22) (by decide +kernel) block2221_5Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_5Unit : (win reps2 5 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 5 1 = [[5, 264]] by decide +kernel]
  exact head2221_5
theorem block2221_6_0_16 : part kit data 2 2 1 [12, 17] (win p22_6 0 16) 42535214725575367994442699891774455807 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6_16_19 : part kit data 2 2 1 [12, 17] (win p22_6 16 3) 20871956612625723947102273601406992 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6Join_0_19 : part kit data 2 2 1 [12, 17] (win p22_6 0 19) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=16) (m:=3) block2221_6_0_16 block2221_6_16_19 (by decide +kernel)
theorem head2221_6 : [[12, 17]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_6) (n:=19) (by decide +kernel) block2221_6Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_6Unit : (win reps2 6 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 6 1 = [[12, 17]] by decide +kernel]
  exact head2221_6
theorem block2221_7_0_15 : part kit data 2 2 1 [12, 48] (win p22_7 0 15) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem head2221_7 : [[12, 48]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_7) (n:=15) (by decide +kernel) block2221_7_0_15) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_7Unit : (win reps2 7 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 7 1 = [[12, 48]] by decide +kernel]
  exact head2221_7

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY9
