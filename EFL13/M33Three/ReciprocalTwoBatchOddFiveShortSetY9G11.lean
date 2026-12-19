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

theorem block2221_8_0_15 : part kit data 2 2 1 [17, 34] (win p22_8 0 15) 42202988856267549205679857427176865279 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_8_15_19 : part kit data 2 2 1 [17, 34] (win p22_8 15 4) 33610540276440250837692356536194744844 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_8Join_0_19 : part kit data 2 2 1 [17, 34] (win p22_8 0 19) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=15) (m:=4) block2221_8_0_15 block2221_8_15_19 (by decide +kernel)
theorem head2221_8 : [[17, 34]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_8) (n:=19) (by decide +kernel) block2221_8Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_8Unit : (win reps2 8 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 8 1 = [[17, 34]] by decide +kernel]
  exact head2221_8
theorem block2221_9_0_14 : part kit data 2 2 1 [17, 40] (win p22_9 0 14) 42533627636917122842264053758346296315 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_9_14_22 : part kit data 2 2 1 [17, 40] (win p22_9 14 8) 34561628222347650996923772022091523398 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_9Join_0_22 : part kit data 2 2 1 [17, 40] (win p22_9 0 22) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=14) (m:=8) block2221_9_0_14 block2221_9_14_22 (by decide +kernel)
theorem head2221_9 : [[17, 40]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_9) (n:=22) (by decide +kernel) block2221_9Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_9Unit : (win reps2 9 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 9 1 = [[17, 40]] by decide +kernel]
  exact head2221_9
theorem block2221_10_0_15 : part kit data 2 2 1 [17, 66] (win p22_10 0 15) 41206067869268923159340345656046706173 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_10_15_21 : part kit data 2 2 1 [17, 66] (win p22_10 15 6) 38889334117326511028708981075459140362 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_10Join_0_21 : part kit data 2 2 1 [17, 66] (win p22_10 0 21) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=15) (m:=6) block2221_10_0_15 block2221_10_15_21 (by decide +kernel)
theorem head2221_10 : [[17, 66]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_10) (n:=21) (by decide +kernel) block2221_10Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_10Unit : (win reps2 10 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 10 1 = [[17, 66]] by decide +kernel]
  exact head2221_10
theorem block2221_11_0_15 : part kit data 2 2 1 [17, 72] (win p22_11 0 15) 41869055429414418050820294637346741119 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_11_15_22 : part kit data 2 2 1 [17, 72] (win p22_11 15 7) 32801437711903564302837024054319473792 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_11Join_0_22 : part kit data 2 2 1 [17, 72] (win p22_11 0 22) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=15) (m:=7) block2221_11_0_15 block2221_11_15_22 (by decide +kernel)
theorem head2221_11 : [[17, 72]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_11) (n:=22) (by decide +kernel) block2221_11Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_11Unit : (win reps2 11 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 11 1 = [[17, 72]] by decide +kernel]
  exact head2221_11
theorem block2221_12_0_15 : part kit data 2 2 1 [17, 130] (win p22_12 0 15) 42501383016331575632438367409736253439 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_12_15_23 : part kit data 2 2 1 [17, 130] (win p22_12 15 8) 41454973401908357038061949054251696128 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_12Join_0_23 : part kit data 2 2 1 [17, 130] (win p22_12 0 23) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=15) (m:=8) block2221_12_0_15 block2221_12_15_23 (by decide +kernel)
theorem head2221_12 : [[17, 130]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_12) (n:=23) (by decide +kernel) block2221_12Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_12Unit : (win reps2 12 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 12 1 = [[17, 130]] by decide +kernel]
  exact head2221_12
theorem block2221_13_0_14 : part kit data 2 2 1 [17, 132] (win p22_13 0 14) 42492783773626749037687106455186799551 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_13_14_22 : part kit data 2 2 1 [17, 132] (win p22_13 14 8) 27382872060627725729919336256884630848 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_13Join_0_22 : part kit data 2 2 1 [17, 132] (win p22_13 0 22) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=14) (m:=8) block2221_13_0_14 block2221_13_14_22 (by decide +kernel)
theorem head2221_13 : [[17, 132]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_13) (n:=22) (by decide +kernel) block2221_13Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_13Unit : (win reps2 13 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 13 1 = [[17, 132]] by decide +kernel]
  exact head2221_13
theorem block2221_14_0_16 : part kit data 2 2 1 [17, 192] (win p22_14 0 16) 42410680730598675849193276372519083005 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_14_16_20 : part kit data 2 2 1 [17, 192] (win p22_14 16 4) 39502994630354419361041925175798819866 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_14Join_0_20 : part kit data 2 2 1 [17, 192] (win p22_14 0 20) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=16) (m:=4) block2221_14_0_16 block2221_14_16_20 (by decide +kernel)
theorem head2221_14 : [[17, 192]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_14) (n:=20) (by decide +kernel) block2221_14Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_14Unit : (win reps2 14 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 14 1 = [[17, 192]] by decide +kernel]
  exact head2221_14
theorem block2221_15_0_15 : part kit data 2 2 1 [17, 260] (win p22_15 0 15) 42535295865117307637773920749483974655 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_15_15_16 : part kit data 2 2 1 [17, 260] (win p22_15 15 1) 10633824045507489792697305400757986304 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_15Join_0_16 : part kit data 2 2 1 [17, 260] (win p22_15 0 16) 42535295865117307932921825928971026431 = true :=
  splitPart (i:=0) (n:=15) (m:=1) block2221_15_0_15 block2221_15_15_16 (by decide +kernel)
theorem head2221_15 : [[17, 260]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_15) (n:=16) (by decide +kernel) block2221_15Join_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_15Unit : (win reps2 15 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 15 1 = [[17, 260]] by decide +kernel]
  exact head2221_15

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY9
