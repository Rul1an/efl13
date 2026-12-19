module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY9G2
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY9G10
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY9G17
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY9G14
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY9End
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y9
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_8_0_12 : part kit data 2 2 1 [5, 258] (win p22_8 0 12) 1990471982260192157500509595184607154357097727 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_8_12_22 : part kit data 2 2 1 [5, 258] (win p22_8 12 10) 89888598332719624292984725258835948380430921663 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_8Join_0_22 : part kit data 2 2 1 [5, 258] (win p22_8 0 22) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=12) (m:=10) block2221_8_0_12 block2221_8_12_22 (by decide +kernel)
theorem head2221_8 : [[5, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_8) (n:=22) (by decide +kernel) block2221_8Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_8Unit : (win reps2 8 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 8 1 = [[5, 258]] by decide +kernel]
  exact head2221_8
theorem block2221_9_0_12 : part kit data 2 2 1 [12, 33] (win p22_9 0 12) 27729453546779296043842531969940051909337374687 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_9_12_21 : part kit data 2 2 1 [12, 33] (win p22_9 12 9) 63614398903374229762788788315993418820953366951 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_9Join_0_21 : part kit data 2 2 1 [12, 33] (win p22_9 0 21) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=12) (m:=9) block2221_9_0_12 block2221_9_12_21 (by decide +kernel)
theorem head2221_9 : [[12, 33]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_9) (n:=21) (by decide +kernel) block2221_9Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_9Unit : (win reps2 9 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 9 1 = [[12, 33]] by decide +kernel]
  exact head2221_9
theorem block2221_10_0_13 : part kit data 2 2 1 [12, 48] (win p22_10 0 13) 68646555495014427608433391637885110331104942079 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_10_13_25 : part kit data 2 2 1 [12, 48] (win p22_10 13 12) 22698734999223032964076336989821273884485970431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_10Join_0_25 : part kit data 2 2 1 [12, 48] (win p22_10 0 25) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=13) (m:=12) block2221_10_0_13 block2221_10_13_25 (by decide +kernel)
theorem head2221_10 : [[12, 48]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_10) (n:=25) (by decide +kernel) block2221_10Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_10Unit : (win reps2 10 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 10 1 = [[12, 48]] by decide +kernel]
  exact head2221_10
theorem block2221_11_0_12 : part kit data 2 2 1 [12, 129] (win p22_11 0 12) 14884015847557420271693103748829478817136828223 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_11_12_25 : part kit data 2 2 1 [12, 129] (win p22_11 12 13) 76526739062333469204336911947707672009305039359 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_11Join_0_25 : part kit data 2 2 1 [12, 129] (win p22_11 0 25) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=12) (m:=13) block2221_11_0_12 block2221_11_12_25 (by decide +kernel)
theorem head2221_11 : [[12, 129]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_11) (n:=25) (by decide +kernel) block2221_11Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_11Unit : (win reps2 11 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 11 1 = [[12, 129]] by decide +kernel]
  exact head2221_11
theorem block2221_12_0_12 : part kit data 2 2 1 [12, 257] (win p22_12 0 12) 32371435508251307153067511391380748863493111167 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_12_12_22 : part kit data 2 2 1 [12, 257] (win p22_12 12 10) 61827261428028783851198915539381591526886360055 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_12Join_0_22 : part kit data 2 2 1 [12, 257] (win p22_12 0 22) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=12) (m:=10) block2221_12_0_12 block2221_12_12_22 (by decide +kernel)
theorem head2221_12 : [[12, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_12) (n:=22) (by decide +kernel) block2221_12Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_12Unit : (win reps2 12 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 12 1 = [[12, 257]] by decide +kernel]
  exact head2221_12
theorem block2221_13_0_11 : part kit data 2 2 1 [33, 66] (win p22_13 0 11) 6166598692969878833839854396735029471262523383 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_13_11_21 : part kit data 2 2 1 [33, 66] (win p22_13 11 10) 85177340752497650767299829341534374032413409583 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_13Join_0_21 : part kit data 2 2 1 [33, 66] (win p22_13 0 21) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=11) (m:=10) block2221_13_0_11 block2221_13_11_21 (by decide +kernel)
theorem head2221_13 : [[33, 66]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_13) (n:=21) (by decide +kernel) block2221_13Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_13Unit : (win reps2 13 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 13 1 = [[33, 66]] by decide +kernel]
  exact head2221_13
theorem block2221_14_0_13 : part kit data 2 2 1 [33, 68] (win p22_14 0 13) 58141843070084876313174819250416558556531646455 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_14_13_23 : part kit data 2 2 1 [33, 68] (win p22_14 13 10) 33204971080859831540313214190318289851861180669 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_14Join_0_23 : part kit data 2 2 1 [33, 68] (win p22_14 0 23) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=13) (m:=10) block2221_14_0_13 block2221_14_13_23 (by decide +kernel)
theorem head2221_14 : [[33, 68]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_14) (n:=23) (by decide +kernel) block2221_14Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_14Unit : (win reps2 14 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 14 1 = [[33, 68]] by decide +kernel]
  exact head2221_14
theorem block2221_15_0_12 : part kit data 2 2 1 [33, 80] (win p22_15 0 12) 4877290359113146917476880953644714617265977283 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_15_12_25 : part kit data 2 2 1 [33, 80] (win p22_15 12 13) 86644970657915514716573231247262651188573440767 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_15Join_0_25 : part kit data 2 2 1 [33, 80] (win p22_15 0 25) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=12) (m:=13) block2221_15_0_12 block2221_15_12_25 (by decide +kernel)
theorem head2221_15 : [[33, 80]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_15) (n:=25) (by decide +kernel) block2221_15Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_15Unit : (win reps2 15 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 15 1 = [[33, 80]] by decide +kernel]
  exact head2221_15

end EFL13M33Three.QuadNine.OddFour.Tables.Y9

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y9
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_16_0_12 : part kit data 2 2 1 [33, 258] (win p22_16 0 12) 59419665103150132243209130900499766924044302191 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_16_12_25 : part kit data 2 2 1 [33, 258] (win p22_16 12 13) 89014791836600060719565751088408200098515355839 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_16Join_0_25 : part kit data 2 2 1 [33, 258] (win p22_16 0 25) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=12) (m:=13) block2221_16_0_12 block2221_16_12_25 (by decide +kernel)
theorem head2221_16 : [[33, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_16) (n:=25) (by decide +kernel) block2221_16Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_16Unit : (win reps2 16 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 16 1 = [[33, 258]] by decide +kernel]
  exact head2221_16
theorem block2221_17_0_12 : part kit data 2 2 1 [40, 68] (win p22_17 0 12) 34596718266691728502987177744698910157934165759 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_17_12_24 : part kit data 2 2 1 [40, 68] (win p22_17 12 12) 56754805459357909888139019336725123458707259903 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_17Join_0_24 : part kit data 2 2 1 [40, 68] (win p22_17 0 24) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=12) (m:=12) block2221_17_0_12 block2221_17_12_24 (by decide +kernel)
theorem head2221_17 : [[40, 68]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_17) (n:=24) (by decide +kernel) block2221_17Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_17Unit : (win reps2 17 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 17 1 = [[40, 68]] by decide +kernel]
  exact head2221_17
theorem block2221_18_0_12 : part kit data 2 2 1 [40, 80] (win p22_18 0 12) 16136111632585205079149952677645024685718728447 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_18_12_25 : part kit data 2 2 1 [40, 80] (win p22_18 12 13) 75230063235247927986202836412245006999615304703 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_18Join_0_25 : part kit data 2 2 1 [40, 80] (win p22_18 0 25) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=12) (m:=13) block2221_18_0_12 block2221_18_12_25 (by decide +kernel)
theorem head2221_18 : [[40, 80]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_18) (n:=25) (by decide +kernel) block2221_18Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_18Unit : (win reps2 18 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 18 1 = [[40, 80]] by decide +kernel]
  exact head2221_18
theorem block2221_19_0_12 : part kit data 2 2 1 [40, 257] (win p22_19 0 12) 54465843526208844485854262409521875871391865327 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_19_12_25 : part kit data 2 2 1 [40, 257] (win p22_19 12 13) 45447070151906823768273865301210251232911503231 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_19Join_0_25 : part kit data 2 2 1 [40, 257] (win p22_19 0 25) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=12) (m:=13) block2221_19_0_12 block2221_19_12_25 (by decide +kernel)
theorem head2221_19 : [[40, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_19) (n:=25) (by decide +kernel) block2221_19Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_19Unit : (win reps2 19 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 19 1 = [[40, 257]] by decide +kernel]
  exact head2221_19

end EFL13M33Three.QuadNine.OddFour.Tables.Y9

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y9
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
theorem book2221Join_10_12 : (win reps2 10 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=10) (n:=1) (m:=1) head2221_10Unit head2221_11Unit
theorem book2221Join_13_15 : (win reps2 13 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=13) (n:=1) (m:=1) head2221_13Unit head2221_14Unit
theorem book2221Join_12_15 : (win reps2 12 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=12) (n:=1) (m:=2) head2221_12Unit book2221Join_13_15
theorem book2221Join_10_15 : (win reps2 10 5).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=10) (n:=2) (m:=3) book2221Join_10_12 book2221Join_12_15
theorem book2221Join_15_17 : (win reps2 15 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=15) (n:=1) (m:=1) head2221_15Unit head2221_16Unit
theorem book2221Join_18_20 : (win reps2 18 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=18) (n:=1) (m:=1) head2221_18Unit head2221_19Unit
theorem book2221Join_17_20 : (win reps2 17 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=17) (n:=1) (m:=2) head2221_17Unit book2221Join_18_20
theorem book2221Join_15_20 : (win reps2 15 5).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=15) (n:=2) (m:=3) book2221Join_15_17 book2221Join_17_20
theorem book2221Join_10_20 : (win reps2 10 10).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=10) (n:=5) (m:=5) book2221Join_10_15 book2221Join_15_20
theorem book2221Join_0_20 : (win reps2 0 20).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=10) (m:=10) book2221Join_0_10 book2221Join_10_20
theorem book2221 : (kit.heads 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  endAll (xs:=reps2) (n:=20) (by decide +kernel) book2221Join_0_20

end EFL13M33Three.QuadNine.OddFour.Tables.Y9

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y9
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem allBook : Book kit data bundle :=
  dispatch kit data bundle book4300 book4210 book4111 book3310 book3220 book3211 book2221
theorem allPending : kit.Pending bundle := pending kit data bundle allFacts allBook

end EFL13M33Three.QuadNine.OddFour.Tables.Y9
namespace EFL13M33Three.QuadNine.OddFour.Tables.Y9
open OddThree.OrbitRows
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem cellInput : OddFour.CellsOK kit := OddFour.Cells.Y9.asCells (K:=kit) (by decide +kernel)
theorem assembled : ∃ K : Slim.Kit roots, OddFour.CellsOK K ∧ K.Checked := by
  refine ⟨kit,cellInput,?_⟩
  intro a b c d hs q hq
  exact ⟨kit.lookup bundle a b q, allPending a b c d hs q hq⟩
end EFL13M33Three.QuadNine.OddFour.Tables.Y9
