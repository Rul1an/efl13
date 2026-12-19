module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY1G3
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY1
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_10_0_14 : part kit data 2 2 1 [17, 34] (win p22_10 0 14) 488469702569707484817752891399277082619 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_10_14_23 : part kit data 2 2 1 [17, 34] (win p22_10 14 9) 192095073144757797699546714715131264070 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_10Join_0_23 : part kit data 2 2 1 [17, 34] (win p22_10 0 23) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=14) (m:=9) block2221_10_0_14 block2221_10_14_23 (by decide +kernel)
theorem head2221_10 : [[17, 34]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_10) (n:=23) (by decide +kernel) block2221_10Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_10Unit : (win reps2 10 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 10 1 = [[17, 34]] by decide +kernel]
  exact head2221_10
theorem block2221_11_0_15 : part kit data 2 2 1 [17, 36] (win p22_11 0 15) 659276315928364264945116445595020427131 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_11_15_21 : part kit data 2 2 1 [17, 36] (win p22_11 15 6) 27272583144006066738791601032978637261 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_11Join_0_21 : part kit data 2 2 1 [17, 36] (win p22_11 0 21) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=15) (m:=6) block2221_11_0_15 block2221_11_15_21 (by decide +kernel)
theorem head2221_11 : [[17, 36]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_11) (n:=21) (by decide +kernel) block2221_11Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_11Unit : (win reps2 11 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 11 1 = [[17, 36]] by decide +kernel]
  exact head2221_11
theorem block2221_12_0_14 : part kit data 2 2 1 [17, 66] (win p22_12 0 14) 510361080439719158111782346106307868543 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_12_14_24 : part kit data 2 2 1 [17, 66] (win p22_12 14 10) 315764555696515361503989626807382445974 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_12Join_0_24 : part kit data 2 2 1 [17, 66] (win p22_12 0 24) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=14) (m:=10) block2221_12_0_14 block2221_12_14_24 (by decide +kernel)
theorem head2221_12 : [[17, 66]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_12) (n:=24) (by decide +kernel) block2221_12Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_12Unit : (win reps2 12 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 12 1 = [[17, 66]] by decide +kernel]
  exact head2221_12
theorem block2221_13_0_15 : part kit data 2 2 1 [17, 72] (win p22_13 0 15) 446537367564804833804806273527510464511 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_13_15_22 : part kit data 2 2 1 [17, 72] (win p22_13 15 7) 239344403441525765668524844013014232075 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_13Join_0_22 : part kit data 2 2 1 [17, 72] (win p22_13 0 22) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=15) (m:=7) block2221_13_0_15 block2221_13_15_22 (by decide +kernel)
theorem head2221_13 : [[17, 72]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_13) (n:=22) (by decide +kernel) block2221_13Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_13Unit : (win reps2 13 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 13 1 = [[17, 72]] by decide +kernel]
  exact head2221_13
theorem block2221_14_0_14 : part kit data 2 2 1 [17, 96] (win p22_14 0 14) 647333861467507515262609898065918652414 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_14_14_22 : part kit data 2 2 1 [17, 96] (win p22_14 14 8) 39326993970087706926321374964331089921 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_14Join_0_22 : part kit data 2 2 1 [17, 96] (win p22_14 0 22) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=14) (m:=8) block2221_14_0_14 block2221_14_14_22 (by decide +kernel)
theorem head2221_14 : [[17, 96]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_14) (n:=22) (by decide +kernel) block2221_14Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_14Unit : (win reps2 14 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 14 1 = [[17, 96]] by decide +kernel]
  exact head2221_14

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY1

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY1
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_15_0_15 : part kit data 2 2 1 [17, 130] (win p22_15 0 15) 680564571581360909161566320173657315327 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_15_15_21 : part kit data 2 2 1 [17, 130] (win p22_15 15 6) 47273429028988796229573798955148226145 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_15Join_0_21 : part kit data 2 2 1 [17, 130] (win p22_15 0 21) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=15) (m:=6) block2221_15_0_15 block2221_15_15_21 (by decide +kernel)
theorem head2221_15 : [[17, 130]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_15) (n:=21) (by decide +kernel) block2221_15Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_15Unit : (win reps2 15 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 15 1 = [[17, 130]] by decide +kernel]
  exact head2221_15
theorem block2221_16_0_14 : part kit data 2 2 1 [17, 136] (win p22_16 0 14) 510235121938488563148225612635508293614 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_16_14_28 : part kit data 2 2 1 [17, 136] (win p22_16 14 14) 181682680706535657272586154488292535765 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_16Join_0_28 : part kit data 2 2 1 [17, 136] (win p22_16 0 28) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=14) (m:=14) block2221_16_0_14 block2221_16_14_28 (by decide +kernel)
theorem head2221_16 : [[17, 136]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_16) (n:=28) (by decide +kernel) block2221_16Join_0_28) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_16Unit : (win reps2 16 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 16 1 = [[17, 136]] by decide +kernel]
  exact head2221_16
theorem block2221_17_0_14 : part kit data 2 2 1 [17, 258] (win p22_17 0 14) 657863834419836237789795651152429150207 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_17_14_22 : part kit data 2 2 1 [17, 258] (win p22_17 14 8) 208792899991435070866093682476375389513 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_17Join_0_22 : part kit data 2 2 1 [17, 258] (win p22_17 0 22) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=14) (m:=8) block2221_17_0_14 block2221_17_14_22 (by decide +kernel)
theorem head2221_17 : [[17, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_17) (n:=22) (by decide +kernel) block2221_17Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_17Unit : (win reps2 17 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 17 1 = [[17, 258]] by decide +kernel]
  exact head2221_17
theorem block2221_18_0_14 : part kit data 2 2 1 [17, 260] (win p22_18 0 14) 489154604205654352629694502574837694339 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_18_14_23 : part kit data 2 2 1 [17, 260] (win p22_18 14 9) 198243318156003708439163049308710274685 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_18Join_0_23 : part kit data 2 2 1 [17, 260] (win p22_18 0 23) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=14) (m:=9) block2221_18_0_14 block2221_18_14_23 (by decide +kernel)
theorem head2221_18 : [[17, 260]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_18) (n:=23) (by decide +kernel) block2221_18Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_18Unit : (win reps2 18 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 18 1 = [[17, 260]] by decide +kernel]
  exact head2221_18
theorem block2221_19_0_14 : part kit data 2 2 1 [17, 264] (win p22_19 0 14) 659212046754740953414585720862161235963 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_19_14_22 : part kit data 2 2 1 [17, 264] (win p22_19 14 8) 152343995993615549016393614372404015927 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_19Join_0_22 : part kit data 2 2 1 [17, 264] (win p22_19 0 22) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=14) (m:=8) block2221_19_0_14 block2221_19_14_22 (by decide +kernel)
theorem head2221_19 : [[17, 264]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_19) (n:=22) (by decide +kernel) block2221_19Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_19Unit : (win reps2 19 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 19 1 = [[17, 264]] by decide +kernel]
  exact head2221_19

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY1
