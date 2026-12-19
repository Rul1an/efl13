module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY7G0
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY7G3
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY7G5
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_8_0_8 : part kit data 2 2 0 [5, 96, 144] (win p32_8 0 8) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_8 : [[5, 96, 144]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_8) (n:=8) (by decide +kernel) block3220_8_0_8) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_8Unit : (win reps3 8 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 8 1 = [[5, 96, 144]] by decide +kernel]
  exact head3220_8
theorem block3220_9_0_10 : part kit data 2 2 0 [5, 96, 258] (win p32_9 0 10) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_9 : [[5, 96, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_9) (n:=10) (by decide +kernel) block3220_9_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_9Unit : (win reps3 9 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 9 1 = [[5, 96, 258]] by decide +kernel]
  exact head3220_9
theorem block3220_10_0_9 : part kit data 2 2 0 [20, 72, 257] (win p32_10 0 9) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_10 : [[20, 72, 257]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_10) (n:=9) (by decide +kernel) block3220_10_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_10Unit : (win reps3 10 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 10 1 = [[20, 72, 257]] by decide +kernel]
  exact head3220_10
theorem block3220_11_0_11 : part kit data 2 2 0 [20, 96, 136] (win p32_11 0 11) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_11 : [[20, 96, 136]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_11) (n:=11) (by decide +kernel) block3220_11_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_11Unit : (win reps3 11 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 11 1 = [[20, 96, 136]] by decide +kernel]
  exact head3220_11
theorem block3220_12_0_8 : part kit data 2 2 0 [20, 96, 257] (win p32_12 0 8) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_12 : [[20, 96, 257]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_12) (n:=8) (by decide +kernel) block3220_12_0_8) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_12Unit : (win reps3 12 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 12 1 = [[20, 96, 257]] by decide +kernel]
  exact head3220_12

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY7

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book3220Join_1_3 : (win reps3 1 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head3220_1Unit head3220_2Unit
theorem book3220Join_0_3 : (win reps3 0 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head3220_0Unit book3220Join_1_3
theorem book3220Join_4_6 : (win reps3 4 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=4) (n:=1) (m:=1) head3220_4Unit head3220_5Unit
theorem book3220Join_3_6 : (win reps3 3 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=3) (n:=1) (m:=2) head3220_3Unit book3220Join_4_6
theorem book3220Join_0_6 : (win reps3 0 6).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=0) (n:=3) (m:=3) book3220Join_0_3 book3220Join_3_6
theorem book3220Join_7_9 : (win reps3 7 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=7) (n:=1) (m:=1) head3220_7Unit head3220_8Unit
theorem book3220Join_6_9 : (win reps3 6 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=6) (n:=1) (m:=2) head3220_6Unit book3220Join_7_9
theorem book3220Join_9_11 : (win reps3 9 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=9) (n:=1) (m:=1) head3220_9Unit head3220_10Unit
theorem book3220Join_11_13 : (win reps3 11 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=11) (n:=1) (m:=1) head3220_11Unit head3220_12Unit
theorem book3220Join_9_13 : (win reps3 9 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=9) (n:=2) (m:=2) book3220Join_9_11 book3220Join_11_13
theorem book3220Join_6_13 : (win reps3 6 7).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=6) (n:=3) (m:=4) book3220Join_6_9 book3220Join_9_13
theorem book3220Join_0_13 : (win reps3 0 13).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=0) (n:=6) (m:=7) book3220Join_0_6 book3220Join_6_13
theorem book3220 : (kit.heads 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  endAll (xs:=reps3) (n:=13) (by decide +kernel) book3220Join_0_13

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY7

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_0_0_8 : part kit data 2 1 1 [3, 20, 72] (win p32_0 0 8) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_0 : [[3, 20, 72]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_0) (n:=8) (by decide +kernel) block3211_0_0_8) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_0Unit : (win reps3 0 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 0 1 = [[3, 20, 72]] by decide +kernel]
  exact head3211_0
theorem block3211_1_0_8 : part kit data 2 1 1 [3, 20, 96] (win p32_1 0 8) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_1 : [[3, 20, 96]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_1) (n:=8) (by decide +kernel) block3211_1_0_8) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_1Unit : (win reps3 1 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 1 1 = [[3, 20, 96]] by decide +kernel]
  exact head3211_1
theorem block3211_2_0_10 : part kit data 2 1 1 [5, 10, 96] (win p32_2 0 10) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_2 : [[5, 10, 96]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_2) (n:=10) (by decide +kernel) block3211_2_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_2Unit : (win reps3 2 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 2 1 = [[5, 10, 96]] by decide +kernel]
  exact head3211_2
theorem block3211_3_0_11 : part kit data 2 1 1 [5, 18, 72] (win p32_3 0 11) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_3 : [[5, 18, 72]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_3) (n:=11) (by decide +kernel) block3211_3_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_3Unit : (win reps3 3 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 3 1 = [[5, 18, 72]] by decide +kernel]
  exact head3211_3
theorem block3211_4_0_12 : part kit data 2 1 1 [5, 18, 96] (win p32_4 0 12) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_4 : [[5, 18, 96]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_4) (n:=12) (by decide +kernel) block3211_4_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_4Unit : (win reps3 4 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 4 1 = [[5, 18, 96]] by decide +kernel]
  exact head3211_4
theorem block3211_5_0_10 : part kit data 2 1 1 [5, 66, 136] (win p32_5 0 10) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_5 : [[5, 66, 136]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_5) (n:=10) (by decide +kernel) block3211_5_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_5Unit : (win reps3 5 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 5 1 = [[5, 66, 136]] by decide +kernel]
  exact head3211_5
theorem block3211_6_0_12 : part kit data 2 1 1 [5, 72, 144] (win p32_6 0 12) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_6 : [[5, 72, 144]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_6) (n:=12) (by decide +kernel) block3211_6_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_6Unit : (win reps3 6 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 6 1 = [[5, 72, 144]] by decide +kernel]
  exact head3211_6
theorem block3211_7_0_10 : part kit data 2 1 1 [5, 72, 258] (win p32_7 0 10) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_7 : [[5, 72, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_7) (n:=10) (by decide +kernel) block3211_7_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_7Unit : (win reps3 7 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 7 1 = [[5, 72, 258]] by decide +kernel]
  exact head3211_7

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY7

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_8_0_8 : part kit data 2 1 1 [5, 96, 144] (win p32_8 0 8) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_8 : [[5, 96, 144]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_8) (n:=8) (by decide +kernel) block3211_8_0_8) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_8Unit : (win reps3 8 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 8 1 = [[5, 96, 144]] by decide +kernel]
  exact head3211_8
theorem block3211_9_0_10 : part kit data 2 1 1 [5, 96, 258] (win p32_9 0 10) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_9 : [[5, 96, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_9) (n:=10) (by decide +kernel) block3211_9_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_9Unit : (win reps3 9 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 9 1 = [[5, 96, 258]] by decide +kernel]
  exact head3211_9
theorem block3211_10_0_9 : part kit data 2 1 1 [20, 72, 257] (win p32_10 0 9) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_10 : [[20, 72, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_10) (n:=9) (by decide +kernel) block3211_10_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_10Unit : (win reps3 10 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 10 1 = [[20, 72, 257]] by decide +kernel]
  exact head3211_10
theorem block3211_11_0_11 : part kit data 2 1 1 [20, 96, 136] (win p32_11 0 11) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_11 : [[20, 96, 136]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_11) (n:=11) (by decide +kernel) block3211_11_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_11Unit : (win reps3 11 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 11 1 = [[20, 96, 136]] by decide +kernel]
  exact head3211_11
theorem block3211_12_0_8 : part kit data 2 1 1 [20, 96, 257] (win p32_12 0 8) 166153499473114484112975882535043071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_12 : [[20, 96, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_12) (n:=8) (by decide +kernel) block3211_12_0_8) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_12Unit : (win reps3 12 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 12 1 = [[20, 96, 257]] by decide +kernel]
  exact head3211_12

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY7

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book3211Join_1_3 : (win reps3 1 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head3211_1Unit head3211_2Unit
theorem book3211Join_0_3 : (win reps3 0 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head3211_0Unit book3211Join_1_3
theorem book3211Join_4_6 : (win reps3 4 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=4) (n:=1) (m:=1) head3211_4Unit head3211_5Unit
theorem book3211Join_3_6 : (win reps3 3 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=3) (n:=1) (m:=2) head3211_3Unit book3211Join_4_6
theorem book3211Join_0_6 : (win reps3 0 6).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=3) (m:=3) book3211Join_0_3 book3211Join_3_6
theorem book3211Join_7_9 : (win reps3 7 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=7) (n:=1) (m:=1) head3211_7Unit head3211_8Unit
theorem book3211Join_6_9 : (win reps3 6 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=6) (n:=1) (m:=2) head3211_6Unit book3211Join_7_9
theorem book3211Join_9_11 : (win reps3 9 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=9) (n:=1) (m:=1) head3211_9Unit head3211_10Unit
theorem book3211Join_11_13 : (win reps3 11 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=11) (n:=1) (m:=1) head3211_11Unit head3211_12Unit
theorem book3211Join_9_13 : (win reps3 9 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=9) (n:=2) (m:=2) book3211Join_9_11 book3211Join_11_13
theorem book3211Join_6_13 : (win reps3 6 7).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=6) (n:=3) (m:=4) book3211Join_6_9 book3211Join_9_13
theorem book3211Join_0_13 : (win reps3 0 13).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=6) (m:=7) book3211Join_0_6 book3211Join_6_13
theorem book3211 : (kit.heads 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  endAll (xs:=reps3) (n:=13) (by decide +kernel) book3211Join_0_13

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY7
