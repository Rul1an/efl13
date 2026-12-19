module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY6G2
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY6G10
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_5_0_10 : part kit data 2 2 1 [9, 20] (win p22_5 0 10) 6060908334630967503894963594973172222725967967236 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_5_10_21 : part kit data 2 2 1 [9, 20] (win p22_5 10 11) 14400067198926101840883974556783269014829994214139 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_5_21_24 : part kit data 2 2 1 [9, 20] (win p22_5 21 3) 2923050663745352716993453545619021094006219081984 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_5Join_10_24 : part kit data 2 2 1 [9, 20] (win p22_5 10 14) 17323117862671454557877428102397534272170325838843 = true :=
  splitPart (i:=10) (n:=11) (m:=3) block2221_5_10_21 block2221_5_21_24 (by decide +kernel)
theorem block2221_5Join_0_24 : part kit data 2 2 1 [9, 20] (win p22_5 0 24) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=10) (m:=14) block2221_5_0_10 block2221_5Join_10_24 (by decide +kernel)
theorem head2221_5 : [[9, 20]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_5) (n:=24) (by decide +kernel) block2221_5Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_5Unit : (win reps2 5 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 5 1 = [[9, 20]] by decide +kernel]
  exact head2221_5
theorem block2221_6_0_10 : part kit data 2 2 1 [9, 66] (win p22_6 0 10) 7174536028512770357644500663775099390110285306076 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6_10_21 : part kit data 2 2 1 [9, 66] (win p22_6 10 11) 2940379476526400488936108052494712373051171923755 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6_21_25 : part kit data 2 2 1 [9, 66] (win p22_6 21 4) 13274844771385720871422956738571874189683489767424 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6Join_10_25 : part kit data 2 2 1 [9, 66] (win p22_6 10 15) 16209512469548147704506784210357910587173683717931 = true :=
  splitPart (i:=10) (n:=11) (m:=4) block2221_6_10_21 block2221_6_21_25 (by decide +kernel)
theorem block2221_6Join_0_25 : part kit data 2 2 1 [9, 66] (win p22_6 0 25) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=10) (m:=15) block2221_6_0_10 block2221_6Join_10_25 (by decide +kernel)
theorem head2221_6 : [[9, 66]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_6) (n:=25) (by decide +kernel) block2221_6Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_6Unit : (win reps2 6 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 6 1 = [[9, 66]] by decide +kernel]
  exact head2221_6
theorem block2221_7_0_11 : part kit data 2 2 1 [9, 68] (win p22_7 0 11) 106942550869450489193186754928563318140049519953 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_7_11_23 : part kit data 2 2 1 [9, 68] (win p22_7 11 12) 17522443239293221134408616911814711916116330121902 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_7_23_24 : part kit data 2 2 1 [9, 68] (win p22_7 23 1) 5846006560893378301631113255634811369170074075136 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_7Join_11_24 : part kit data 2 2 1 [9, 68] (win p22_7 11 13) 23368449800186599436039727749597884056025638865582 = true :=
  splitPart (i:=11) (n:=12) (m:=1) block2221_7_11_23 block2221_7_23_24 (by decide +kernel)
theorem block2221_7Join_0_24 : part kit data 2 2 1 [9, 68] (win p22_7 0 24) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=11) (m:=13) block2221_7_0_11 block2221_7Join_11_24 (by decide +kernel)
theorem head2221_7 : [[9, 68]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_7) (n:=24) (by decide +kernel) block2221_7Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_7Unit : (win reps2 7 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 7 1 = [[9, 68]] by decide +kernel]
  exact head2221_7
theorem block2221_8_0_11 : part kit data 2 2 1 [9, 80] (win p22_8 0 11) 20463638177382867045983370029266829605879514079498 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_8_11_22 : part kit data 2 2 1 [9, 80] (win p22_8 11 11) 13335723874355550452575062619329330208893480789717 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_8_22_25 : part kit data 2 2 1 [9, 80] (win p22_8 22 3) 1279531764112993834739752393241691252500522351664 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_8Join_11_25 : part kit data 2 2 1 [9, 80] (win p22_8 11 14) 14614541991482990356749851384057180718151484899061 = true :=
  splitPart (i:=11) (n:=11) (m:=3) block2221_8_11_22 block2221_8_22_25 (by decide +kernel)
theorem block2221_8Join_0_25 : part kit data 2 2 1 [9, 80] (win p22_8 0 25) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=11) (m:=14) block2221_8_0_11 block2221_8Join_11_25 (by decide +kernel)
theorem head2221_8 : [[9, 80]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_8) (n:=25) (by decide +kernel) block2221_8Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_8Unit : (win reps2 8 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 8 1 = [[9, 80]] by decide +kernel]
  exact head2221_8
theorem block2221_9_0_11 : part kit data 2 2 1 [9, 144] (win p22_9 0 11) 576735730946720594341716259652548196264423205000 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_9_11_22 : part kit data 2 2 1 [9, 144] (win p22_9 11 11) 14769021791495566359349235040472828617968327849595 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_9_22_26 : part kit data 2 2 1 [9, 144] (win p22_9 22 4) 10961507588274660160628767285009463616080137160972 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_9Join_11_26 : part kit data 2 2 1 [9, 144] (win p22_9 11 15) 22807325398391000083996079511601897787795547619199 = true :=
  splitPart (i:=11) (n:=11) (m:=4) block2221_9_11_22 block2221_9_22_26 (by decide +kernel)
theorem block2221_9Join_0_26 : part kit data 2 2 1 [9, 144] (win p22_9 0 26) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=11) (m:=15) block2221_9_0_11 block2221_9Join_11_26 (by decide +kernel)
theorem head2221_9 : [[9, 144]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_9) (n:=26) (by decide +kernel) block2221_9Join_0_26) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_9Unit : (win reps2 9 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 9 1 = [[9, 144]] by decide +kernel]
  exact head2221_9

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_10_0_10 : part kit data 2 2 1 [9, 192] (win p22_10 0 10) 13530480453367132484758269546467168713039512009329 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_10_10_21 : part kit data 2 2 1 [9, 192] (win p22_10 10 11) 3732074444113956610205927125116560740333288498574 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_10_21_27 : part kit data 2 2 1 [9, 192] (win p22_10 21 6) 6121471299840108315101185133423506353922744254464 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_10Join_10_27 : part kit data 2 2 1 [9, 192] (win p22_10 10 17) 9853545743954064925306471527855671340722571519374 = true :=
  splitPart (i:=10) (n:=11) (m:=6) block2221_10_10_21 block2221_10_21_27 (by decide +kernel)
theorem block2221_10Join_0_27 : part kit data 2 2 1 [9, 192] (win p22_10 0 27) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=10) (m:=17) block2221_10_0_10 block2221_10Join_10_27 (by decide +kernel)
theorem head2221_10 : [[9, 192]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_10) (n:=27) (by decide +kernel) block2221_10Join_0_27) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_10Unit : (win reps2 10 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 10 1 = [[9, 192]] by decide +kernel]
  exact head2221_10
theorem block2221_11_0_11 : part kit data 2 2 1 [9, 258] (win p22_11 0 11) 15589726855535693915414783207558548924060952571787 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_11_11_21 : part kit data 2 2 1 [9, 258] (win p22_11 11 10) 17680927030913298258959303493790651847175948038260 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_11_21_28 : part kit data 2 2 1 [9, 258] (win p22_11 21 7) 1900654218023456146712865169213863136573686128640 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_11Join_11_28 : part kit data 2 2 1 [9, 258] (win p22_11 11 17) 19535730893584303880589060885962894522471595765876 = true :=
  splitPart (i:=11) (n:=10) (m:=7) block2221_11_11_21 block2221_11_21_28 (by decide +kernel)
theorem block2221_11Join_0_28 : part kit data 2 2 1 [9, 258] (win p22_11 0 28) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=11) (m:=17) block2221_11_0_11 block2221_11Join_11_28 (by decide +kernel)
theorem head2221_11 : [[9, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_11) (n:=28) (by decide +kernel) block2221_11Join_0_28) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_11Unit : (win reps2 11 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 11 1 = [[9, 258]] by decide +kernel]
  exact head2221_11
theorem block2221_12_0_10 : part kit data 2 2 1 [12, 80] (win p22_12 0 10) 14024125527168308296527640175728256421037649894363 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_12_10_20 : part kit data 2 2 1 [12, 80] (win p22_12 10 10) 8778295842859876377234446753363943897344824110189 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_12_20_23 : part kit data 2 2 1 [12, 80] (win p22_12 20 3) 582318452473775943420858277562590312879945678848 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_12Join_10_23 : part kit data 2 2 1 [12, 80] (win p22_12 10 13) 9360614295333652158396028182823632794385473137773 = true :=
  splitPart (i:=10) (n:=10) (m:=3) block2221_12_10_20 block2221_12_20_23 (by decide +kernel)
theorem block2221_12Join_0_23 : part kit data 2 2 1 [12, 80] (win p22_12 0 23) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=10) (m:=13) block2221_12_0_10 block2221_12Join_10_23 (by decide +kernel)
theorem head2221_12 : [[12, 80]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_12) (n:=23) (by decide +kernel) block2221_12Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_12Unit : (win reps2 12 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 12 1 = [[12, 80]] by decide +kernel]
  exact head2221_12
theorem block2221_13_0_10 : part kit data 2 2 1 [12, 144] (win p22_13 0 10) 956609373085153657661261404667662349021050274352 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_13_10_22 : part kit data 2 2 1 [12, 144] (win p22_13 10 12) 14766018188180052738729422000771294164927982305227 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_13_22_24 : part kit data 2 2 1 [12, 144] (win p22_13 22 2) 7672883606918811360439913204599101252449121337348 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_13Join_10_24 : part kit data 2 2 1 [12, 144] (win p22_13 10 14) 22438901795098864099169257834117633836335261253583 = true :=
  splitPart (i:=10) (n:=12) (m:=2) block2221_13_10_22 block2221_13_22_24 (by decide +kernel)
theorem block2221_13Join_0_24 : part kit data 2 2 1 [12, 144] (win p22_13 0 24) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=10) (m:=14) block2221_13_0_10 block2221_13Join_10_24 (by decide +kernel)
theorem head2221_13 : [[12, 144]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_13) (n:=24) (by decide +kernel) block2221_13Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_13Unit : (win reps2 13 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 13 1 = [[12, 144]] by decide +kernel]
  exact head2221_13
theorem block2221_14_0_12 : part kit data 2 2 1 [12, 192] (win p22_14 0 12) 6153616022891148638371140645938463538521848051027 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_14_12_24 : part kit data 2 2 1 [12, 192] (win p22_14 12 12) 17253246137518496180959042265724389707462626351788 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_14Join_0_24 : part kit data 2 2 1 [12, 192] (win p22_14 0 24) 23384026197294446691258957323460528314494920687615 = true :=
  splitPart (i:=0) (n:=12) (m:=12) block2221_14_0_12 block2221_14_12_24 (by decide +kernel)
theorem head2221_14 : [[12, 192]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_14) (n:=24) (by decide +kernel) block2221_14Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_14Unit : (win reps2 14 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 14 1 = [[12, 192]] by decide +kernel]
  exact head2221_14

end EFL13M33Three.QuadNine.OddFour.Tables.Y6
