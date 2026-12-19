module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY3G0
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY3G3
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY3G9
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_5_0_14 : part kit data 2 2 1 [10, 36] (win p22_5 0 14) 419038475365797176460145410603451678719 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_5_14_20 : part kit data 2 2 1 [10, 36] (win p22_5 14 6) 304116073621738234670997461258185217334 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_5Join_0_20 : part kit data 2 2 1 [10, 36] (win p22_5 0 20) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=14) (m:=6) block2221_5_0_14 block2221_5_14_20 (by decide +kernel)
theorem head2221_5 : [[10, 36]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_5) (n:=20) (by decide +kernel) block2221_5Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_5Unit : (win reps2 5 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 5 1 = [[10, 36]] by decide +kernel]
  exact head2221_5
theorem block2221_6_0_14 : part kit data 2 2 1 [10, 129] (win p22_6 0 14) 487804985772819758660105227477506833663 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6_14_25 : part kit data 2 2 1 [10, 129] (win p22_6 14 11) 533301739976608500052123908830645676926 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6Join_0_25 : part kit data 2 2 1 [10, 129] (win p22_6 0 25) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=14) (m:=11) block2221_6_0_14 block2221_6_14_25 (by decide +kernel)
theorem head2221_6 : [[10, 129]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_6) (n:=25) (by decide +kernel) block2221_6Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_6Unit : (win reps2 6 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 6 1 = [[10, 129]] by decide +kernel]
  exact head2221_6
theorem block2221_7_0_14 : part kit data 2 2 1 [10, 132] (win p22_7 0 14) 505020862739132605421381650906871758839 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_7_14_22 : part kit data 2 2 1 [10, 132] (win p22_7 14 8) 528163470039204431196440037646576881643 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_7Join_0_22 : part kit data 2 2 1 [10, 132] (win p22_7 0 22) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=14) (m:=8) block2221_7_0_14 block2221_7_14_22 (by decide +kernel)
theorem head2221_7 : [[10, 132]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_7) (n:=22) (by decide +kernel) block2221_7Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_7Unit : (win reps2 7 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 7 1 = [[10, 132]] by decide +kernel]
  exact head2221_7
theorem block2221_8_0_14 : part kit data 2 2 1 [10, 144] (win p22_8 0 14) 677275392706832857107248061349627944959 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_8_14_24 : part kit data 2 2 1 [10, 144] (win p22_8 14 10) 35867120184526418192222331864163990857 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_8Join_0_24 : part kit data 2 2 1 [10, 144] (win p22_8 0 24) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=14) (m:=10) block2221_8_0_14 block2221_8_14_24 (by decide +kernel)
theorem head2221_8 : [[10, 144]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_8) (n:=24) (by decide +kernel) block2221_8Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_8Unit : (win reps2 8 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 8 1 = [[10, 144]] by decide +kernel]
  exact head2221_8
theorem block2221_9_0_14 : part kit data 2 2 1 [10, 192] (win p22_9 0 14) 675995017328837968865352115475097583615 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_9_14_23 : part kit data 2 2 1 [10, 192] (win p22_9 14 9) 642651169056488197144961695088035827646 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_9Join_0_23 : part kit data 2 2 1 [10, 192] (win p22_9 0 23) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=14) (m:=9) block2221_9_0_14 block2221_9_14_23 (by decide +kernel)
theorem head2221_9 : [[10, 192]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_9) (n:=23) (by decide +kernel) block2221_9Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_9Unit : (win reps2 9 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 9 1 = [[10, 192]] by decide +kernel]
  exact head2221_9

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY3

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_10_0_14 : part kit data 2 2 1 [10, 272] (win p22_10 0 14) 552936776447092423431438502508835110775 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_10_14_25 : part kit data 2 2 1 [10, 272] (win p22_10 14 11) 650772970373264000380343039814904227743 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_10Join_0_25 : part kit data 2 2 1 [10, 272] (win p22_10 0 25) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=14) (m:=11) block2221_10_0_14 block2221_10_14_25 (by decide +kernel)
theorem head2221_10 : [[10, 272]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_10) (n:=25) (by decide +kernel) block2221_10Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_10Unit : (win reps2 10 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 10 1 = [[10, 272]] by decide +kernel]
  exact head2221_10
theorem block2221_11_0_13 : part kit data 2 2 1 [10, 288] (win p22_11 0 13) 671139922729232408223419373334125461487 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_11_13_26 : part kit data 2 2 1 [10, 288] (win p22_11 13 13) 31191260858798089458778613160974732861 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_11_26_29 : part kit data 2 2 1 [10, 288] (win p22_11 26 3) 341611730555724462417177786665746838530 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_11Join_13_29 : part kit data 2 2 1 [10, 288] (win p22_11 13 16) 371473629047774011773842544860241854015 = true :=
  splitPart (i:=13) (n:=13) (m:=3) block2221_11_13_26 block2221_11_26_29 (by decide +kernel)
theorem block2221_11Join_0_29 : part kit data 2 2 1 [10, 288] (win p22_11 0 29) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=13) (m:=16) block2221_11_0_13 block2221_11Join_13_29 (by decide +kernel)
theorem head2221_11 : [[10, 288]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_11) (n:=29) (by decide +kernel) block2221_11Join_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_11Unit : (win reps2 11 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 11 1 = [[10, 288]] by decide +kernel]
  exact head2221_11
theorem block2221_12_0_14 : part kit data 2 2 1 [40, 144] (win p22_12 0 14) 679193391918234729078401500196529766399 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_12_14_20 : part kit data 2 2 1 [40, 144] (win p22_12 14 6) 75809408276253583031061899064500793448 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_12Join_0_20 : part kit data 2 2 1 [40, 144] (win p22_12 0 20) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=14) (m:=6) block2221_12_0_14 block2221_12_14_20 (by decide +kernel)
theorem head2221_12 : [[40, 144]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_12) (n:=20) (by decide +kernel) block2221_12Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_12Unit : (win reps2 12 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 12 1 = [[40, 144]] by decide +kernel]
  exact head2221_12
theorem block2221_13_0_13 : part kit data 2 2 1 [40, 192] (win p22_13 0 13) 674248221840480654235433179944209874943 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_13_13_24 : part kit data 2 2 1 [40, 192] (win p22_13 13 11) 476873769397609280509113845110632069293 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_13Join_0_24 : part kit data 2 2 1 [40, 192] (win p22_13 0 24) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=13) (m:=11) block2221_13_0_13 block2221_13_13_24 (by decide +kernel)
theorem head2221_13 : [[40, 192]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_13) (n:=24) (by decide +kernel) block2221_13Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_13Unit : (win reps2 13 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 13 1 = [[40, 192]] by decide +kernel]
  exact head2221_13

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY3

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY3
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

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY3
