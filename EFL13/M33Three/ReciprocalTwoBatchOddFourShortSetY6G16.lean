module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY6G2
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY6G10
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY6G12
@[expose] public section
set_option Elab.async false

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_24_0_28 : part kit data 2 2 0 [12, 144, 257] (win p32_24 0 28) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_24 : [[12, 144, 257]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_24) (n:=28) (by decide +kernel) block3220_24_0_28) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_24Unit : (win reps3 24 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 24 1 = [[12, 144, 257]] by decide +kernel]
  exact head3220_24
theorem block3220_25_0_25 : part kit data 2 2 0 [12, 192, 257] (win p32_25 0 25) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_25 : [[12, 192, 257]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_25) (n:=25) (by decide +kernel) block3220_25_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_25Unit : (win reps3 25 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 25 1 = [[12, 192, 257]] by decide +kernel]
  exact head3220_25
theorem block3220_26_0_34 : part kit data 2 2 0 [24, 96, 257] (win p32_26 0 34) 23292670780708938788004076921266028586227378159615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_26_34_39 : part kit data 2 2 0 [24, 96, 257] (win p32_26 34 5) 2323665688740188860578656843243861117632545457285 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_26Join_0_39 : part kit data 2 2 0 [24, 96, 257] (win p32_26 0 39) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=34) (m:=5) block3220_26_0_34 block3220_26_34_39 (by decide +kernel)
theorem head3220_26 : [[24, 96, 257]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_26) (n:=39) (by decide +kernel) block3220_26Join_0_39) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_26Unit : (win reps3 26 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 26 1 = [[24, 96, 257]] by decide +kernel]
  exact head3220_26
theorem block3220_27_0_31 : part kit data 2 2 0 [24, 160, 257] (win p32_27 0 31) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_27 : [[24, 160, 257]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_27) (n:=31) (by decide +kernel) block3220_27_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_27Unit : (win reps3 27 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 27 1 = [[24, 160, 257]] by decide +kernel]
  exact head3220_27

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book3220Join_1_3 : (win reps3 1 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head3220_1Unit head3220_2Unit
theorem book3220Join_0_3 : (win reps3 0 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head3220_0Unit book3220Join_1_3
theorem book3220Join_3_5 : (win reps3 3 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=3) (n:=1) (m:=1) head3220_3Unit head3220_4Unit
theorem book3220Join_5_7 : (win reps3 5 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=5) (n:=1) (m:=1) head3220_5Unit head3220_6Unit
theorem book3220Join_3_7 : (win reps3 3 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=3) (n:=2) (m:=2) book3220Join_3_5 book3220Join_5_7
theorem book3220Join_0_7 : (win reps3 0 7).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=0) (n:=3) (m:=4) book3220Join_0_3 book3220Join_3_7
theorem book3220Join_8_10 : (win reps3 8 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=8) (n:=1) (m:=1) head3220_8Unit head3220_9Unit
theorem book3220Join_7_10 : (win reps3 7 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=7) (n:=1) (m:=2) head3220_7Unit book3220Join_8_10
theorem book3220Join_10_12 : (win reps3 10 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=10) (n:=1) (m:=1) head3220_10Unit head3220_11Unit
theorem book3220Join_12_14 : (win reps3 12 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=12) (n:=1) (m:=1) head3220_12Unit head3220_13Unit
theorem book3220Join_10_14 : (win reps3 10 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=10) (n:=2) (m:=2) book3220Join_10_12 book3220Join_12_14
theorem book3220Join_7_14 : (win reps3 7 7).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=7) (n:=3) (m:=4) book3220Join_7_10 book3220Join_10_14
theorem book3220Join_0_14 : (win reps3 0 14).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=0) (n:=7) (m:=7) book3220Join_0_7 book3220Join_7_14
theorem book3220Join_15_17 : (win reps3 15 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=15) (n:=1) (m:=1) head3220_15Unit head3220_16Unit
theorem book3220Join_14_17 : (win reps3 14 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=14) (n:=1) (m:=2) head3220_14Unit book3220Join_15_17
theorem book3220Join_17_19 : (win reps3 17 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=17) (n:=1) (m:=1) head3220_17Unit head3220_18Unit
theorem book3220Join_19_21 : (win reps3 19 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=19) (n:=1) (m:=1) head3220_19Unit head3220_20Unit
theorem book3220Join_17_21 : (win reps3 17 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=17) (n:=2) (m:=2) book3220Join_17_19 book3220Join_19_21
theorem book3220Join_14_21 : (win reps3 14 7).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=14) (n:=3) (m:=4) book3220Join_14_17 book3220Join_17_21
theorem book3220Join_22_24 : (win reps3 22 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=22) (n:=1) (m:=1) head3220_22Unit head3220_23Unit
theorem book3220Join_21_24 : (win reps3 21 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=21) (n:=1) (m:=2) head3220_21Unit book3220Join_22_24
theorem book3220Join_24_26 : (win reps3 24 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=24) (n:=1) (m:=1) head3220_24Unit head3220_25Unit
theorem book3220Join_26_28 : (win reps3 26 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=26) (n:=1) (m:=1) head3220_26Unit head3220_27Unit
theorem book3220Join_24_28 : (win reps3 24 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=24) (n:=2) (m:=2) book3220Join_24_26 book3220Join_26_28
theorem book3220Join_21_28 : (win reps3 21 7).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=21) (n:=3) (m:=4) book3220Join_21_24 book3220Join_24_28
theorem book3220Join_14_28 : (win reps3 14 14).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=14) (n:=7) (m:=7) book3220Join_14_21 book3220Join_21_28
theorem book3220Join_0_28 : (win reps3 0 28).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=0) (n:=14) (m:=14) book3220Join_0_14 book3220Join_14_28
theorem book3220 : (kit.heads 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  endAll (xs:=reps3) (n:=28) (by decide +kernel) book3220Join_0_28

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_0_0_17 : part kit data 2 1 1 [5, 10, 80] (win p32_0 0 17) 14848991520653077245487428229509495838186629756411 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_0_17_30 : part kit data 2 1 1 [5, 10, 80] (win p32_0 17 13) 11688962403822452937366759791349967945867687092223 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_0Join_0_30 : part kit data 2 1 1 [5, 10, 80] (win p32_0 0 30) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=13) block3211_0_0_17 block3211_0_17_30 (by decide +kernel)
theorem head3211_0 : [[5, 10, 80]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_0) (n:=30) (by decide +kernel) block3211_0Join_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_0Unit : (win reps3 0 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 0 1 = [[5, 10, 80]] by decide +kernel]
  exact head3211_0
theorem block3211_1_0_17 : part kit data 2 1 1 [5, 10, 144] (win p32_1 0 17) 16527382978156020101865630053758604742999480858615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_1_17_29 : part kit data 2 1 1 [5, 10, 144] (win p32_1 17 12) 8354923020307505111731148814657185584881138359039 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_1Join_0_29 : part kit data 2 1 1 [5, 10, 144] (win p32_1 0 29) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=12) block3211_1_0_17 block3211_1_17_29 (by decide +kernel)
theorem head3211_1 : [[5, 10, 144]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_1) (n:=29) (by decide +kernel) block3211_1Join_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_1Unit : (win reps3 1 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 1 1 = [[5, 10, 144]] by decide +kernel]
  exact head3211_1
theorem block3211_2_0_17 : part kit data 2 1 1 [5, 10, 192] (win p32_2 0 17) 21693922669717761906543881980182061132602096222207 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_2_17_34 : part kit data 2 1 1 [5, 10, 192] (win p32_2 17 17) 5903361037798747989375122339111968026417228945615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_2_34_36 : part kit data 2 1 1 [5, 10, 192] (win p32_2 34 2) 1649184714371571749802349622527650282323709016145 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_2Join_17_36 : part kit data 2 1 1 [5, 10, 192] (win p32_2 17 19) 7552545746720484956456526644163406617242792376543 = true :=
  splitPart (i:=17) (n:=17) (m:=2) block3211_2_17_34 block3211_2_34_36 (by decide +kernel)
theorem block3211_2Join_0_36 : part kit data 2 1 1 [5, 10, 192] (win p32_2 0 36) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=19) block3211_2_0_17 block3211_2Join_17_36 (by decide +kernel)
theorem head3211_2 : [[5, 10, 192]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_2) (n:=36) (by decide +kernel) block3211_2Join_0_36) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_2Unit : (win reps3 2 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 2 1 = [[5, 10, 192]] by decide +kernel]
  exact head3211_2
theorem block3211_3_0_17 : part kit data 2 1 1 [5, 24, 96] (win p32_3 0 17) 3284625167646765333857745679395252908637273055231 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_3_17_29 : part kit data 2 1 1 [5, 24, 96] (win p32_3 17 12) 23108062568056820870876433624226741064355494674111 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_3Join_0_29 : part kit data 2 1 1 [5, 24, 96] (win p32_3 0 29) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=12) block3211_3_0_17 block3211_3_17_29 (by decide +kernel)
theorem head3211_3 : [[5, 24, 96]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_3) (n:=29) (by decide +kernel) block3211_3Join_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_3Unit : (win reps3 3 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 3 1 = [[5, 24, 96]] by decide +kernel]
  exact head3211_3
theorem block3211_4_0_17 : part kit data 2 1 1 [5, 24, 160] (win p32_4 0 17) 86971830502955445794019994223459039080221765359 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_4_17_34 : part kit data 2 1 1 [5, 24, 160] (win p32_4 17 17) 23372212288851291041680059853543371712172094642175 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_4Join_0_34 : part kit data 2 1 1 [5, 24, 160] (win p32_4 0 34) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=17) block3211_4_0_17 block3211_4_17_34 (by decide +kernel)
theorem head3211_4 : [[5, 24, 160]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_4) (n:=34) (by decide +kernel) block3211_4Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_4Unit : (win reps3 4 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 4 1 = [[5, 24, 160]] by decide +kernel]
  exact head3211_4

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_5_0_18 : part kit data 2 1 1 [5, 24, 258] (win p32_5 0 18) 15344300209837738676924740625814499344019481427967 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_5_18_31 : part kit data 2 1 1 [5, 24, 258] (win p32_5 18 13) 22675665062025188318341632880995468679255540028669 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_5Join_0_31 : part kit data 2 1 1 [5, 24, 258] (win p32_5 0 31) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=18) (m:=13) block3211_5_0_18 block3211_5_18_31 (by decide +kernel)
theorem head3211_5 : [[5, 24, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_5) (n:=31) (by decide +kernel) block3211_5Join_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_5Unit : (win reps3 5 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 5 1 = [[5, 24, 258]] by decide +kernel]
  exact head3211_5
theorem block3211_6_0_17 : part kit data 2 1 1 [5, 136, 258] (win p32_6 0 17) 13129245253073922431109970131780470650988033736699 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_6_17_30 : part kit data 2 1 1 [5, 136, 258] (win p32_6 17 13) 11326465985126199503688994034658871411553249180670 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_6Join_0_30 : part kit data 2 1 1 [5, 136, 258] (win p32_6 0 30) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=13) block3211_6_0_17 block3211_6_17_30 (by decide +kernel)
theorem head3211_6 : [[5, 136, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_6) (n:=30) (by decide +kernel) block3211_6Join_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_6Unit : (win reps3 6 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 6 1 = [[5, 136, 258]] by decide +kernel]
  exact head3211_6
theorem block3211_7_0_17 : part kit data 2 1 1 [9, 18, 36] (win p32_7 0 17) 15403748753090148674468430616117844502599251787519 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_7_17_31 : part kit data 2 1 1 [9, 18, 36] (win p32_7 17 14) 7981035017681948519728888200827912044664405543242 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_7Join_0_31 : part kit data 2 1 1 [9, 18, 36] (win p32_7 0 31) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=14) block3211_7_0_17 block3211_7_17_31 (by decide +kernel)
theorem head3211_7 : [[9, 18, 36]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_7) (n:=31) (by decide +kernel) block3211_7Join_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_7Unit : (win reps3 7 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 7 1 = [[9, 18, 36]] by decide +kernel]
  exact head3211_7
theorem block3211_8_0_17 : part kit data 2 1 1 [9, 18, 96] (win p32_8 0 17) 8858816405674773440872752181320639095639801233375 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_8_17_32 : part kit data 2 1 1 [9, 18, 96] (win p32_8 17 15) 14546330036921878019027766101592267800867235689959 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_8Join_0_32 : part kit data 2 1 1 [9, 18, 96] (win p32_8 0 32) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=15) block3211_8_0_17 block3211_8_17_32 (by decide +kernel)
theorem head3211_8 : [[9, 18, 96]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_8) (n:=32) (by decide +kernel) block3211_8Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_8Unit : (win reps3 8 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 8 1 = [[9, 18, 96]] by decide +kernel]
  exact head3211_8
theorem block3211_9_0_16 : part kit data 2 1 1 [9, 18, 160] (win p32_9 0 16) 21822225477511856431237928533374993231187665747967 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_9_16_31 : part kit data 2 1 1 [9, 18, 160] (win p32_9 16 15) 1950779555691371452043782959619820842163986441371 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_9Join_0_31 : part kit data 2 1 1 [9, 18, 160] (win p32_9 0 31) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=16) (m:=15) block3211_9_0_16 block3211_9_16_31 (by decide +kernel)
theorem head3211_9 : [[9, 18, 160]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_9) (n:=31) (by decide +kernel) block3211_9Join_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_9Unit : (win reps3 9 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 9 1 = [[9, 18, 160]] by decide +kernel]
  exact head3211_9

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_10_0_18 : part kit data 2 1 1 [9, 20, 66] (win p32_10 0 18) 5726017013332172552723182659093133606443755192063 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_10_18_30 : part kit data 2 1 1 [9, 20, 66] (win p32_10 18 12) 17659491063847457720202295659007549034363409129956 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_10Join_0_30 : part kit data 2 1 1 [9, 20, 66] (win p32_10 0 30) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=18) (m:=12) block3211_10_0_18 block3211_10_18_30 (by decide +kernel)
theorem head3211_10 : [[9, 20, 66]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_10) (n:=30) (by decide +kernel) block3211_10Join_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_10Unit : (win reps3 10 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 10 1 = [[9, 20, 66]] by decide +kernel]
  exact head3211_10
theorem block3211_11_0_17 : part kit data 2 1 1 [9, 20, 96] (win p32_11 0 17) 2349101915409687914996421094473029141905308383739 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_11_17_30 : part kit data 2 1 1 [9, 20, 96] (win p32_11 17 13) 23289998031028894756605255739481201680583910354652 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_11Join_0_30 : part kit data 2 1 1 [9, 20, 96] (win p32_11 0 30) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=13) block3211_11_0_17 block3211_11_17_30 (by decide +kernel)
theorem head3211_11 : [[9, 20, 96]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_11) (n:=30) (by decide +kernel) block3211_11Join_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_11Unit : (win reps3 11 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 11 1 = [[9, 20, 96]] by decide +kernel]
  exact head3211_11
theorem block3211_12_0_18 : part kit data 2 1 1 [9, 20, 160] (win p32_12 0 18) 14472112477995408892685750854875744807942879182847 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_12_18_29 : part kit data 2 1 1 [9, 20, 160] (win p32_12 18 11) 20801988632416066163329685015164306257931795702499 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_12Join_0_29 : part kit data 2 1 1 [9, 20, 160] (win p32_12 0 29) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=18) (m:=11) block3211_12_0_18 block3211_12_18_29 (by decide +kernel)
theorem head3211_12 : [[9, 20, 160]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_12) (n:=29) (by decide +kernel) block3211_12Join_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_12Unit : (win reps3 12 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 12 1 = [[9, 20, 160]] by decide +kernel]
  exact head3211_12
theorem block3211_13_0_17 : part kit data 2 1 1 [9, 20, 192] (win p32_13 0 17) 17921853497209455492355448187806388214418238340975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_13_17_33 : part kit data 2 1 1 [9, 20, 192] (win p32_13 17 16) 17160479167988940139828662315786320145645303423193 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_13Join_0_33 : part kit data 2 1 1 [9, 20, 192] (win p32_13 0 33) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=16) block3211_13_0_17 block3211_13_17_33 (by decide +kernel)
theorem head3211_13 : [[9, 20, 192]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_13) (n:=33) (by decide +kernel) block3211_13Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_13Unit : (win reps3 13 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 13 1 = [[9, 20, 192]] by decide +kernel]
  exact head3211_13
theorem block3211_14_0_18 : part kit data 2 1 1 [9, 20, 258] (win p32_14 0 18) 16967114418582592507966982553902905056169654189567 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_14_18_25 : part kit data 2 1 1 [9, 20, 258] (win p32_14 18 7) 21825834789985687157523337630484863661786847879712 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_14Join_0_25 : part kit data 2 1 1 [9, 20, 258] (win p32_14 0 25) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=18) (m:=7) block3211_14_0_18 block3211_14_18_25 (by decide +kernel)
theorem head3211_14 : [[9, 20, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_14) (n:=25) (by decide +kernel) block3211_14Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_14Unit : (win reps3 14 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 14 1 = [[9, 20, 258]] by decide +kernel]
  exact head3211_14

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_15_0_17 : part kit data 2 1 1 [9, 66, 144] (win p32_15 0 17) 18832611357863322182478481979297744869779686031355 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_15_17_27 : part kit data 2 1 1 [9, 66, 144] (win p32_15 17 10) 4918295075060864616811269378132578006887835894390 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_15Join_0_27 : part kit data 2 1 1 [9, 66, 144] (win p32_15 0 27) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=10) block3211_15_0_17 block3211_15_17_27 (by decide +kernel)
theorem head3211_15 : [[9, 66, 144]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_15) (n:=27) (by decide +kernel) block3211_15Join_0_27) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_15Unit : (win reps3 15 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 15 1 = [[9, 66, 144]] by decide +kernel]
  exact head3211_15
theorem block3211_16_0_17 : part kit data 2 1 1 [9, 68, 144] (win p32_16 0 17) 18583210962914267767270886617828758753167057813487 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_16_17_34 : part kit data 2 1 1 [9, 68, 144] (win p32_16 17 17) 5531608154349189231207287372506836588052728231551 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_16Join_0_34 : part kit data 2 1 1 [9, 68, 144] (win p32_16 0 34) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=17) block3211_16_0_17 block3211_16_17_34 (by decide +kernel)
theorem head3211_16 : [[9, 68, 144]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_16) (n:=34) (by decide +kernel) block3211_16Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_16Unit : (win reps3 16 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 16 1 = [[9, 68, 144]] by decide +kernel]
  exact head3211_16
theorem block3211_17_0_17 : part kit data 2 1 1 [9, 68, 258] (win p32_17 0 17) 15960904010808569275593990914712353016327299923935 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_17_17_35 : part kit data 2 1 1 [9, 68, 258] (win p32_17 17 18) 20088776096185492888854680288453298288187729425019 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_17Join_0_35 : part kit data 2 1 1 [9, 68, 258] (win p32_17 0 35) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=18) block3211_17_0_17 block3211_17_17_35 (by decide +kernel)
theorem head3211_17 : [[9, 68, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_17) (n:=35) (by decide +kernel) block3211_17Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_17Unit : (win reps3 17 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 17 1 = [[9, 68, 258]] by decide +kernel]
  exact head3211_17
theorem block3211_18_0_17 : part kit data 2 1 1 [9, 80, 160] (win p32_18 0 17) 19096289412772204326538408675055140642289895866367 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_18_17_34 : part kit data 2 1 1 [9, 80, 160] (win p32_18 17 17) 5844577167270985989423146873738865467960660522751 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_18_34_36 : part kit data 2 1 1 [9, 80, 160] (win p32_18 34 2) 3568207790256813340485258116044383384724575251 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_18Join_17_36 : part kit data 2 1 1 [9, 80, 160] (win p32_18 17 19) 5844577167356057311320127372180589848148952676095 = true :=
  splitPart (i:=17) (n:=17) (m:=2) block3211_18_17_34 block3211_18_34_36 (by decide +kernel)
theorem block3211_18Join_0_36 : part kit data 2 1 1 [9, 80, 160] (win p32_18 0 36) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=19) block3211_18_0_17 block3211_18Join_17_36 (by decide +kernel)
theorem head3211_18 : [[9, 80, 160]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_18) (n:=36) (by decide +kernel) block3211_18Join_0_36) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_18Unit : (win reps3 18 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 18 1 = [[9, 80, 160]] by decide +kernel]
  exact head3211_18
theorem block3211_19_0_17 : part kit data 2 1 1 [9, 80, 258] (win p32_19 0 17) 9773697410561955108020667740978555848873847291903 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_19_17_29 : part kit data 2 1 1 [9, 80, 258] (win p32_19 17 12) 16606838303038849347207837890154645353984452107516 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_19Join_0_29 : part kit data 2 1 1 [9, 80, 258] (win p32_19 0 29) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=12) block3211_19_0_17 block3211_19_17_29 (by decide +kernel)
theorem head3211_19 : [[9, 80, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_19) (n:=29) (by decide +kernel) block3211_19Join_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_19Unit : (win reps3 19 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 19 1 = [[9, 80, 258]] by decide +kernel]
  exact head3211_19

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_20_0_18 : part kit data 2 1 1 [9, 144, 258] (win p32_20 0 18) 16898254944101824088281960320162667917018621018111 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_20_18_28 : part kit data 2 1 1 [9, 144, 258] (win p32_20 18 10) 21899634238779826443722789366135514403379057792684 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_20Join_0_28 : part kit data 2 1 1 [9, 144, 258] (win p32_20 0 28) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=18) (m:=10) block3211_20_0_18 block3211_20_18_28 (by decide +kernel)
theorem head3211_20 : [[9, 144, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_20) (n:=28) (by decide +kernel) block3211_20Join_0_28) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_20Unit : (win reps3 20 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 20 1 = [[9, 144, 258]] by decide +kernel]
  exact head3211_20
theorem block3211_21_0_18 : part kit data 2 1 1 [9, 192, 258] (win p32_21 0 18) 21642395447791837172887708279109424655158963339263 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_21_18_28 : part kit data 2 1 1 [9, 192, 258] (win p32_21 18 10) 16429615171419205124151385215939127523171254729436 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_21Join_0_28 : part kit data 2 1 1 [9, 192, 258] (win p32_21 0 28) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=18) (m:=10) block3211_21_0_18 block3211_21_18_28 (by decide +kernel)
theorem head3211_21 : [[9, 192, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_21) (n:=28) (by decide +kernel) block3211_21Join_0_28) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_21Unit : (win reps3 21 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 21 1 = [[9, 192, 258]] by decide +kernel]
  exact head3211_21
theorem block3211_22_0_18 : part kit data 2 1 1 [12, 80, 160] (win p32_22 0 18) 16280514049990625557861862529850634569570406334463 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_22_18_32 : part kit data 2 1 1 [12, 80, 160] (win p32_22 18 14) 10036151264955606488397256759756218866325956452095 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_22Join_0_32 : part kit data 2 1 1 [12, 80, 160] (win p32_22 0 32) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=18) (m:=14) block3211_22_0_18 block3211_22_18_32 (by decide +kernel)
theorem head3211_22 : [[12, 80, 160]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_22) (n:=32) (by decide +kernel) block3211_22Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_22Unit : (win reps3 22 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 22 1 = [[12, 80, 160]] by decide +kernel]
  exact head3211_22
theorem block3211_23_0_17 : part kit data 2 1 1 [12, 80, 257] (win p32_23 0 17) 23149677922649212465077953300462298681365791490047 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_23_17_29 : part kit data 2 1 1 [12, 80, 257] (win p32_23 17 12) 4646751420586402102353333048376501601382834127102 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_23Join_0_29 : part kit data 2 1 1 [12, 80, 257] (win p32_23 0 29) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=12) block3211_23_0_17 block3211_23_17_29 (by decide +kernel)
theorem head3211_23 : [[12, 80, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_23) (n:=29) (by decide +kernel) block3211_23Join_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_23Unit : (win reps3 23 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 23 1 = [[12, 80, 257]] by decide +kernel]
  exact head3211_23
theorem block3211_24_0_17 : part kit data 2 1 1 [12, 144, 257] (win p32_24 0 17) 6390933272580010470484423451639018976990111727485 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_24_17_28 : part kit data 2 1 1 [12, 144, 257] (win p32_24 17 11) 17536943432415558230152270126345752708638505437870 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_24Join_0_28 : part kit data 2 1 1 [12, 144, 257] (win p32_24 0 28) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=11) block3211_24_0_17 block3211_24_17_28 (by decide +kernel)
theorem head3211_24 : [[12, 144, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_24) (n:=28) (by decide +kernel) block3211_24Join_0_28) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_24Unit : (win reps3 24 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 24 1 = [[12, 144, 257]] by decide +kernel]
  exact head3211_24

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_25_0_19 : part kit data 2 1 1 [12, 192, 257] (win p32_25 0 19) 21142399847872399850877448521726611031537559273471 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_25_19_25 : part kit data 2 1 1 [12, 192, 257] (win p32_25 19 6) 8278012810238722465628756080317352793670301604170 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_25Join_0_25 : part kit data 2 1 1 [12, 192, 257] (win p32_25 0 25) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=19) (m:=6) block3211_25_0_19 block3211_25_19_25 (by decide +kernel)
theorem head3211_25 : [[12, 192, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_25) (n:=25) (by decide +kernel) block3211_25Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_25Unit : (win reps3 25 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 25 1 = [[12, 192, 257]] by decide +kernel]
  exact head3211_25
theorem block3211_26_0_17 : part kit data 2 1 1 [24, 96, 257] (win p32_26 0 17) 21237432616786907104907033667437787287315864877045 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_26_17_33 : part kit data 2 1 1 [24, 96, 257] (win p32_26 17 16) 2097707858616222585433396047980742912577695108094 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_26_33_39 : part kit data 2 1 1 [24, 96, 257] (win p32_26 33 6) 2323665688790700011196314747961939314253246661767 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_26Join_17_39 : part kit data 2 1 1 [24, 96, 257] (win p32_26 17 22) 2919903296853293309319680136244185946366503014399 = true :=
  splitPart (i:=17) (n:=16) (m:=6) block3211_26_17_33 block3211_26_33_39 (by decide +kernel)
theorem block3211_26Join_0_39 : part kit data 2 1 1 [24, 96, 257] (win p32_26 0 39) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=17) (m:=22) block3211_26_0_17 block3211_26Join_17_39 (by decide +kernel)
theorem head3211_26 : [[24, 96, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_26) (n:=39) (by decide +kernel) block3211_26Join_0_39) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_26Unit : (win reps3 26 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 26 1 = [[24, 96, 257]] by decide +kernel]
  exact head3211_26
theorem block3211_27_0_18 : part kit data 2 1 1 [24, 160, 257] (win p32_27 0 18) 22581710540105764749781284326496634994067880013823 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_27_18_31 : part kit data 2 1 1 [24, 160, 257] (win p32_27 18 13) 22731405020926063588831716709887301492808517399981 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_27Join_0_31 : part kit data 2 1 1 [24, 160, 257] (win p32_27 0 31) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=18) (m:=13) block3211_27_0_18 block3211_27_18_31 (by decide +kernel)
theorem head3211_27 : [[24, 160, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_27) (n:=31) (by decide +kernel) block3211_27Join_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_27Unit : (win reps3 27 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 27 1 = [[24, 160, 257]] by decide +kernel]
  exact head3211_27

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book3211Join_1_3 : (win reps3 1 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head3211_1Unit head3211_2Unit
theorem book3211Join_0_3 : (win reps3 0 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head3211_0Unit book3211Join_1_3
theorem book3211Join_3_5 : (win reps3 3 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=3) (n:=1) (m:=1) head3211_3Unit head3211_4Unit
theorem book3211Join_5_7 : (win reps3 5 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=5) (n:=1) (m:=1) head3211_5Unit head3211_6Unit
theorem book3211Join_3_7 : (win reps3 3 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=3) (n:=2) (m:=2) book3211Join_3_5 book3211Join_5_7
theorem book3211Join_0_7 : (win reps3 0 7).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=3) (m:=4) book3211Join_0_3 book3211Join_3_7
theorem book3211Join_8_10 : (win reps3 8 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=8) (n:=1) (m:=1) head3211_8Unit head3211_9Unit
theorem book3211Join_7_10 : (win reps3 7 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=7) (n:=1) (m:=2) head3211_7Unit book3211Join_8_10
theorem book3211Join_10_12 : (win reps3 10 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=10) (n:=1) (m:=1) head3211_10Unit head3211_11Unit
theorem book3211Join_12_14 : (win reps3 12 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=12) (n:=1) (m:=1) head3211_12Unit head3211_13Unit
theorem book3211Join_10_14 : (win reps3 10 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=10) (n:=2) (m:=2) book3211Join_10_12 book3211Join_12_14
theorem book3211Join_7_14 : (win reps3 7 7).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=7) (n:=3) (m:=4) book3211Join_7_10 book3211Join_10_14
theorem book3211Join_0_14 : (win reps3 0 14).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=7) (m:=7) book3211Join_0_7 book3211Join_7_14
theorem book3211Join_15_17 : (win reps3 15 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=15) (n:=1) (m:=1) head3211_15Unit head3211_16Unit
theorem book3211Join_14_17 : (win reps3 14 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=14) (n:=1) (m:=2) head3211_14Unit book3211Join_15_17
theorem book3211Join_17_19 : (win reps3 17 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=17) (n:=1) (m:=1) head3211_17Unit head3211_18Unit
theorem book3211Join_19_21 : (win reps3 19 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=19) (n:=1) (m:=1) head3211_19Unit head3211_20Unit
theorem book3211Join_17_21 : (win reps3 17 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=17) (n:=2) (m:=2) book3211Join_17_19 book3211Join_19_21
theorem book3211Join_14_21 : (win reps3 14 7).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=14) (n:=3) (m:=4) book3211Join_14_17 book3211Join_17_21
theorem book3211Join_22_24 : (win reps3 22 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=22) (n:=1) (m:=1) head3211_22Unit head3211_23Unit
theorem book3211Join_21_24 : (win reps3 21 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=21) (n:=1) (m:=2) head3211_21Unit book3211Join_22_24
theorem book3211Join_24_26 : (win reps3 24 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=24) (n:=1) (m:=1) head3211_24Unit head3211_25Unit
theorem book3211Join_26_28 : (win reps3 26 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=26) (n:=1) (m:=1) head3211_26Unit head3211_27Unit
theorem book3211Join_24_28 : (win reps3 24 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=24) (n:=2) (m:=2) book3211Join_24_26 book3211Join_26_28
theorem book3211Join_21_28 : (win reps3 21 7).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=21) (n:=3) (m:=4) book3211Join_21_24 book3211Join_24_28
theorem book3211Join_14_28 : (win reps3 14 14).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=14) (n:=7) (m:=7) book3211Join_14_21 book3211Join_21_28
theorem book3211Join_0_28 : (win reps3 0 28).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=14) (m:=14) book3211Join_0_14 book3211Join_14_28
theorem book3211 : (kit.heads 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  endAll (xs:=reps3) (n:=28) (by decide +kernel) book3211Join_0_28

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_0_0_11 : part kit data 2 2 1 [5, 10] (win p22_0 0 11) 1766747373450248354053625572314104110377439278823 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_0_11_23 : part kit data 2 2 1 [5, 10] (win p22_0 11 12) 21617814020642090147028745829404964095856124222461 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_0_23_24 : part kit data 2 2 1 [5, 10] (win p22_0 23 1) 178776869368188808134832076958628184626036753 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_0Join_11_24 : part kit data 2 2 1 [5, 10] (win p22_0 11 13) 21617992449062314608795894074986324713910101728253 = true :=
  splitPart (i:=11) (n:=12) (m:=1) block2221_0_11_23 block2221_0_23_24 (by decide +kernel)
theorem block2221_0Join_0_24 : part kit data 2 2 1 [5, 10] (win p22_0 0 24) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=11) (m:=13) block2221_0_0_11 block2221_0Join_11_24 (by decide +kernel)
theorem head2221_0 : [[5, 10]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_0) (n:=24) (by decide +kernel) block2221_0Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_0Unit : (win reps2 0 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 0 1 = [[5, 10]] by decide +kernel]
  exact head2221_0
theorem block2221_1_0_12 : part kit data 2 2 1 [5, 24] (win p22_1 0 12) 15381988219291196879185767529447059139440066706924 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_1_12_23 : part kit data 2 2 1 [5, 24] (win p22_1 12 11) 7767973298225093980247955403303561927536375973551 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_1_23_25 : part kit data 2 2 1 [5, 24] (win p22_1 23 2) 234292217749574416368472498868854712918795654292 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_1Join_12_25 : part kit data 2 2 1 [5, 24] (win p22_1 12 13) 8002220913803706599626792003466778026623568434879 = true :=
  splitPart (i:=12) (n:=11) (m:=2) block2221_1_12_23 block2221_1_23_25 (by decide +kernel)
theorem block2221_1Join_0_25 : part kit data 2 2 1 [5, 24] (win p22_1 0 25) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=13) block2221_1_0_12 block2221_1Join_12_25 (by decide +kernel)
theorem head2221_1 : [[5, 24]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_1) (n:=25) (by decide +kernel) block2221_1Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_1Unit : (win reps2 1 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 1 1 = [[5, 24]] by decide +kernel]
  exact head2221_1
theorem block2221_2_0_11 : part kit data 2 2 1 [5, 136] (win p22_2 0 11) 11223640261694613771910485158372082986526253397967 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_2_11_22 : part kit data 2 2 1 [5, 136] (win p22_2 11 11) 11795365930447282486326580337051056693093287315770 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_2_22_25 : part kit data 2 2 1 [5, 136] (win p22_2 22 3) 371085807851867674499529206899308332634204013354 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_2Join_11_25 : part kit data 2 2 1 [5, 136] (win p22_2 11 14) 12166451738299150160826109543950365025727491328826 = true :=
  splitPart (i:=11) (n:=11) (m:=3) block2221_2_11_22 block2221_2_22_25 (by decide +kernel)
theorem block2221_2Join_0_25 : part kit data 2 2 1 [5, 136] (win p22_2 0 25) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=11) (m:=14) block2221_2_0_11 block2221_2Join_11_25 (by decide +kernel)
theorem head2221_2 : [[5, 136]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_2) (n:=25) (by decide +kernel) block2221_2Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_2Unit : (win reps2 2 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 2 1 = [[5, 136]] by decide +kernel]
  exact head2221_2
theorem block2221_3_0_12 : part kit data 2 2 1 [5, 258] (win p22_3 0 12) 979330853732077280381414024663765349675332280254 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_3_12_24 : part kit data 2 2 1 [5, 258] (win p22_3 12 12) 22955590587165188459970832124309993492727501667935 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_3_24_29 : part kit data 2 2 1 [5, 258] (win p22_3 24 5) 1096148615899624828537525772989064250453410207756 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_3Join_12_29 : part kit data 2 2 1 [5, 258] (win p22_3 12 17) 23320988384398032601410730565068012426292665253471 = true :=
  splitPart (i:=12) (n:=12) (m:=5) block2221_3_12_24 block2221_3_24_29 (by decide +kernel)
theorem block2221_3Join_0_29 : part kit data 2 2 1 [5, 258] (win p22_3 0 29) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=17) block2221_3_0_12 block2221_3Join_12_29 (by decide +kernel)
theorem head2221_3 : [[5, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_3) (n:=29) (by decide +kernel) block2221_3Join_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_3Unit : (win reps2 3 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 3 1 = [[5, 258]] by decide +kernel]
  exact head2221_3
theorem block2221_4_0_10 : part kit data 2 2 1 [9, 18] (win p22_4 0 10) 1664852332672178491886515530911993243814168208270 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_4_10_20 : part kit data 2 2 1 [9, 18] (win p22_4 10 10) 20620905347064600980402771283815875712916862041121 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_4_20_23 : part kit data 2 2 1 [9, 18] (win p22_4 20 3) 2559820421399811703353012964702968724560659742800 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_4Join_10_23 : part kit data 2 2 1 [9, 18] (win p22_4 10 13) 23180720190555854115732487511215354640515287907441 = true :=
  splitPart (i:=10) (n:=10) (m:=3) block2221_4_10_20 block2221_4_20_23 (by decide +kernel)
theorem block2221_4Join_0_23 : part kit data 2 2 1 [9, 18] (win p22_4 0 23) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=10) (m:=13) block2221_4_0_10 block2221_4Join_10_23 (by decide +kernel)
theorem head2221_4 : [[9, 18]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_4) (n:=23) (by decide +kernel) block2221_4Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_4Unit : (win reps2 4 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 4 1 = [[9, 18]] by decide +kernel]
  exact head2221_4

end EFL13M33Three.QuadNine.OddFour.Tables.Y6
