module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY3G2
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY3G10
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY3G20
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY3End
@[expose] public section
set_option Elab.async false

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_0_0_19 : part kit data 2 1 1 [5, 10, 48] (win p32_0 0 19) 371586746297870375343783509865685756205680864264191 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_0_19_28 : part kit data 2 1 1 [5, 10, 48] (win p32_0 19 9) 210324279388027735639822533272162070954954410688495 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_0Join_0_28 : part kit data 2 1 1 [5, 10, 48] (win p32_0 0 28) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=19) (m:=9) block3211_0_0_19 block3211_0_19_28 (by decide +kernel)
theorem head3211_0 : [[5, 10, 48]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_0) (n:=28) (by decide +kernel) block3211_0Join_0_28) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_0Unit : (win reps3 0 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 0 1 = [[5, 10, 48]] by decide +kernel]
  exact head3211_0
theorem block3211_1_0_17 : part kit data 2 1 1 [5, 10, 80] (win p32_1 0 17) 360214286628142036372323473038070939111491322527741 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_1_17_30 : part kit data 2 1 1 [5, 10, 80] (win p32_1 17 13) 22741380007518028277246549406317645351329155242751 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_1Join_0_30 : part kit data 2 1 1 [5, 10, 80] (win p32_1 0 30) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=13) block3211_1_0_17 block3211_1_17_30 (by decide +kernel)
theorem head3211_1 : [[5, 10, 80]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_1) (n:=30) (by decide +kernel) block3211_1Join_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_1Unit : (win reps3 1 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 1 1 = [[5, 10, 80]] by decide +kernel]
  exact head3211_1
theorem block3211_2_0_18 : part kit data 2 1 1 [5, 10, 192] (win p32_2 0 18) 313488878738865870509022408389509879844971187503039 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_2_18_25 : part kit data 2 1 1 [5, 10, 192] (win p32_2 18 7) 365066822875917397777316067280506740477835790557183 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_2Join_0_25 : part kit data 2 1 1 [5, 10, 192] (win p32_2 0 25) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=7) block3211_2_0_18 block3211_2_18_25 (by decide +kernel)
theorem head3211_2 : [[5, 10, 192]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_2) (n:=25) (by decide +kernel) block3211_2Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_2Unit : (win reps3 2 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 2 1 = [[5, 10, 192]] by decide +kernel]
  exact head3211_2
theorem block3211_3_0_18 : part kit data 2 1 1 [5, 18, 40] (win p32_3 0 18) 110689123569570201659129777268813981321561419741339 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_3_18_33 : part kit data 2 1 1 [5, 18, 40] (win p32_3 18 15) 265738922951412380575615865919636679335191187816319 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_3Join_0_33 : part kit data 2 1 1 [5, 18, 40] (win p32_3 0 33) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=15) block3211_3_0_18 block3211_3_18_33 (by decide +kernel)
theorem head3211_3 : [[5, 18, 40]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_3) (n:=33) (by decide +kernel) block3211_3Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_3Unit : (win reps3 3 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 3 1 = [[5, 18, 40]] by decide +kernel]
  exact head3211_3
theorem block3211_4_0_17 : part kit data 2 1 1 [5, 18, 136] (win p32_4 0 17) 86796335519469355286921179544040935162458067173263 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_4_17_35 : part kit data 2 1 1 [5, 18, 136] (win p32_4 17 18) 346369419960193556892231914570439454614724181663227 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_4Join_0_35 : part kit data 2 1 1 [5, 18, 136] (win p32_4 0 35) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=18) block3211_4_0_17 block3211_4_17_35 (by decide +kernel)
theorem head3211_4 : [[5, 18, 136]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_4) (n:=35) (by decide +kernel) block3211_4Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_4Unit : (win reps3 4 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 4 1 = [[5, 18, 136]] by decide +kernel]
  exact head3211_4

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_5_0_18 : part kit data 2 1 1 [5, 18, 160] (win p32_5 0 18) 372866852923084192564021729574011184593274875641823 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_5_18_31 : part kit data 2 1 1 [5, 18, 160] (win p32_5 18 13) 91891398326516391300681116856894536159498520739823 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_5Join_0_31 : part kit data 2 1 1 [5, 18, 160] (win p32_5 0 31) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=13) block3211_5_0_18 block3211_5_18_31 (by decide +kernel)
theorem head3211_5 : [[5, 18, 160]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_5) (n:=31) (by decide +kernel) block3211_5Join_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_5Unit : (win reps3 5 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 5 1 = [[5, 18, 160]] by decide +kernel]
  exact head3211_5
theorem block3211_6_0_18 : part kit data 2 1 1 [5, 18, 192] (win p32_6 0 18) 326240310782422714232000238472828822500126899568607 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_6_18_33 : part kit data 2 1 1 [5, 18, 192] (win p32_6 18 15) 366562849726121562347108302126481083509823557506927 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_6Join_0_33 : part kit data 2 1 1 [5, 18, 192] (win p32_6 0 33) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=15) block3211_6_0_18 block3211_6_18_33 (by decide +kernel)
theorem head3211_6 : [[5, 18, 192]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_6) (n:=33) (by decide +kernel) block3211_6Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_6Unit : (win reps3 6 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 6 1 = [[5, 18, 192]] by decide +kernel]
  exact head3211_6
theorem block3211_7_0_17 : part kit data 2 1 1 [5, 18, 264] (win p32_7 0 17) 273958532501536593967378337794645597046663223967607 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_7_17_30 : part kit data 2 1 1 [5, 18, 264] (win p32_7 17 13) 185062258583638511800233245155958879562493755308015 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_7Join_0_30 : part kit data 2 1 1 [5, 18, 264] (win p32_7 0 30) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=13) block3211_7_0_17 block3211_7_17_30 (by decide +kernel)
theorem head3211_7 : [[5, 18, 264]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_7) (n:=30) (by decide +kernel) block3211_7Join_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_7Unit : (win reps3 7 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 7 1 = [[5, 18, 264]] by decide +kernel]
  exact head3211_7
theorem block3211_8_0_18 : part kit data 2 1 1 [5, 24, 34] (win p32_8 0 18) 371221220575929689068718964409496220182061259882479 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_8_18_25 : part kit data 2 1 1 [5, 24, 34] (win p32_8 18 7) 4595356216487030053635500756881312556275740913533 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_8Join_0_25 : part kit data 2 1 1 [5, 24, 34] (win p32_8 0 25) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=7) block3211_8_0_18 block3211_8_18_25 (by decide +kernel)
theorem head3211_8 : [[5, 24, 34]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_8) (n:=25) (by decide +kernel) block3211_8Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_8Unit : (win reps3 8 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 8 1 = [[5, 24, 34]] by decide +kernel]
  exact head3211_8
theorem block3211_9_0_18 : part kit data 2 1 1 [5, 24, 66] (win p32_9 0 18) 280536589201736276567471602783921608521960191425535 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_9_18_27 : part kit data 2 1 1 [5, 24, 66] (win p32_9 18 9) 370205013138040634786696184421322495973499567587311 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_9Join_0_27 : part kit data 2 1 1 [5, 24, 66] (win p32_9 0 27) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=9) block3211_9_0_18 block3211_9_18_27 (by decide +kernel)
theorem head3211_9 : [[5, 24, 66]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_9) (n:=27) (by decide +kernel) block3211_9Join_0_27) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_9Unit : (win reps3 9 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 9 1 = [[5, 24, 66]] by decide +kernel]
  exact head3211_9

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_10_0_19 : part kit data 2 1 1 [5, 24, 160] (win p32_10 0 19) 256102292030582816467798228905591384161823743803391 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_10_19_30 : part kit data 2 1 1 [5, 24, 160] (win p32_10 19 11) 169208301836212092835631341245494829946932480352239 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_10Join_0_30 : part kit data 2 1 1 [5, 24, 160] (win p32_10 0 30) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=19) (m:=11) block3211_10_0_19 block3211_10_19_30 (by decide +kernel)
theorem head3211_10 : [[5, 24, 160]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_10) (n:=30) (by decide +kernel) block3211_10Join_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_10Unit : (win reps3 10 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 10 1 = [[5, 24, 160]] by decide +kernel]
  exact head3211_10
theorem block3211_11_0_17 : part kit data 2 1 1 [5, 24, 192] (win p32_11 0 17) 372985662716612588904531758756742716030116738105343 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_11_17_32 : part kit data 2 1 1 [5, 24, 192] (win p32_11 17 15) 262950350128672315870965530199957238734659222495229 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_11Join_0_32 : part kit data 2 1 1 [5, 24, 192] (win p32_11 0 32) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=15) block3211_11_0_17 block3211_11_17_32 (by decide +kernel)
theorem head3211_11 : [[5, 24, 192]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_11) (n:=32) (by decide +kernel) block3211_11Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_11Unit : (win reps3 11 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 11 1 = [[5, 24, 192]] by decide +kernel]
  exact head3211_11
theorem block3211_12_0_19 : part kit data 2 1 1 [5, 24, 258] (win p32_12 0 19) 268161460624602404040421611704323201826203094745087 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_12_19_31 : part kit data 2 1 1 [5, 24, 258] (win p32_12 19 12) 157516680725579564182325494339923777209881064910823 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_12Join_0_31 : part kit data 2 1 1 [5, 24, 258] (win p32_12 0 31) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=19) (m:=12) block3211_12_0_19 block3211_12_19_31 (by decide +kernel)
theorem head3211_12 : [[5, 24, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_12) (n:=31) (by decide +kernel) block3211_12Join_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_12Unit : (win reps3 12 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 12 1 = [[5, 24, 258]] by decide +kernel]
  exact head3211_12
theorem block3211_13_0_19 : part kit data 2 1 1 [5, 48, 66] (win p32_13 0 19) 126305678231483082846795798953984831063076412293119 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_13_19_33 : part kit data 2 1 1 [5, 48, 66] (win p32_13 19 14) 365141695577969176488511181840689308291828596005883 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_13Join_0_33 : part kit data 2 1 1 [5, 48, 66] (win p32_13 0 33) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=19) (m:=14) block3211_13_0_19 block3211_13_19_33 (by decide +kernel)
theorem head3211_13 : [[5, 48, 66]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_13) (n:=33) (by decide +kernel) block3211_13Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_13Unit : (win reps3 13 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 13 1 = [[5, 48, 66]] by decide +kernel]
  exact head3211_13
theorem block3211_14_0_17 : part kit data 2 1 1 [5, 48, 192] (win p32_14 0 17) 185969985010107327210173189408059382460182232432111 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_14_17_30 : part kit data 2 1 1 [5, 48, 192] (win p32_14 17 13) 363879418707973129374015219783784535415962714120191 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_14Join_0_30 : part kit data 2 1 1 [5, 48, 192] (win p32_14 0 30) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=13) block3211_14_0_17 block3211_14_17_30 (by decide +kernel)
theorem head3211_14 : [[5, 48, 192]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_14) (n:=30) (by decide +kernel) block3211_14Join_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_14Unit : (win reps3 14 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 14 1 = [[5, 48, 192]] by decide +kernel]
  exact head3211_14

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_15_0_18 : part kit data 2 1 1 [5, 48, 258] (win p32_15 0 18) 302256771130850635649530526220381832081198966358015 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_15_18_30 : part kit data 2 1 1 [5, 48, 258] (win p32_15 18 12) 81073549403373958122214035310382413807657725221749 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_15Join_0_30 : part kit data 2 1 1 [5, 48, 258] (win p32_15 0 30) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=12) block3211_15_0_18 block3211_15_18_30 (by decide +kernel)
theorem head3211_15 : [[5, 48, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_15) (n:=30) (by decide +kernel) block3211_15Join_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_15Unit : (win reps3 15 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 15 1 = [[5, 48, 258]] by decide +kernel]
  exact head3211_15
theorem block3211_16_0_17 : part kit data 2 1 1 [5, 66, 136] (win p32_16 0 17) 99205039588638786309628771401341027169173044723199 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_16_17_33 : part kit data 2 1 1 [5, 66, 136] (win p32_16 17 16) 276218199123080382423144166653327499378287622405119 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_16Join_0_33 : part kit data 2 1 1 [5, 66, 136] (win p32_16 0 33) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=16) block3211_16_0_17 block3211_16_17_33 (by decide +kernel)
theorem head3211_16 : [[5, 66, 136]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_16) (n:=33) (by decide +kernel) block3211_16Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_16Unit : (win reps3 16 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 16 1 = [[5, 66, 136]] by decide +kernel]
  exact head3211_16
theorem block3211_17_0_18 : part kit data 2 1 1 [5, 66, 160] (win p32_17 0 18) 210428582501620368994047430865785562197641407234047 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_17_18_30 : part kit data 2 1 1 [5, 66, 160] (win p32_17 18 12) 186792445044047679225186283966567064992812459884269 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_17Join_0_30 : part kit data 2 1 1 [5, 66, 160] (win p32_17 0 30) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=12) block3211_17_0_18 block3211_17_18_30 (by decide +kernel)
theorem head3211_17 : [[5, 66, 160]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_17) (n:=30) (by decide +kernel) block3211_17Join_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_17Unit : (win reps3 17 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 17 1 = [[5, 66, 160]] by decide +kernel]
  exact head3211_17
theorem block3211_18_0_18 : part kit data 2 1 1 [5, 66, 264] (win p32_18 0 18) 86936487055741018746954272822069014824288217071615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_18_18_30 : part kit data 2 1 1 [5, 66, 264] (win p32_18 18 12) 298912224573607382154193851255988523217419762867071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_18Join_0_30 : part kit data 2 1 1 [5, 66, 264] (win p32_18 0 30) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=12) block3211_18_0_18 block3211_18_18_30 (by decide +kernel)
theorem head3211_18 : [[5, 66, 264]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_18) (n:=30) (by decide +kernel) block3211_18Join_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_18Unit : (win reps3 18 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 18 1 = [[5, 66, 264]] by decide +kernel]
  exact head3211_18
theorem block3211_19_0_18 : part kit data 2 1 1 [5, 80, 160] (win p32_19 0 18) 162843223136373075483522939707629356145098564288511 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_19_18_28 : part kit data 2 1 1 [5, 80, 160] (win p32_19 18 10) 227441241188171490384523737240649243551366033267662 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_19Join_0_28 : part kit data 2 1 1 [5, 80, 160] (win p32_19 0 28) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=10) block3211_19_0_18 block3211_19_18_28 (by decide +kernel)
theorem head3211_19 : [[5, 80, 160]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_19) (n:=28) (by decide +kernel) block3211_19Join_0_28) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_19Unit : (win reps3 19 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 19 1 = [[5, 80, 160]] by decide +kernel]
  exact head3211_19

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_20_0_18 : part kit data 2 1 1 [5, 80, 258] (win p32_20 0 18) 10875288332048477898598749136371714582131654000637 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_20_18_36 : part kit data 2 1 1 [5, 80, 258] (win p32_20 18 18) 354870759388669684011883524902716582254270159200255 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_20_36_37 : part kit data 2 1 1 [5, 80, 258] (win p32_20 36 1) 13524342677511947290604983585925714287555701119692 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_20Join_18_37 : part kit data 2 1 1 [5, 80, 258] (win p32_20 18 19) 368024374478001203663520863993521629052930193301503 = true :=
  splitPart (i:=18) (n:=18) (m:=1) block3211_20_18_36 block3211_20_36_37 (by decide +kernel)
theorem block3211_20Join_0_37 : part kit data 2 1 1 [5, 80, 258] (win p32_20 0 37) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=19) block3211_20_0_18 block3211_20Join_18_37 (by decide +kernel)
theorem head3211_20 : [[5, 80, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_20) (n:=37) (by decide +kernel) block3211_20Join_0_37) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_20Unit : (win reps3 20 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 20 1 = [[5, 80, 258]] by decide +kernel]
  exact head3211_20
theorem block3211_21_0_18 : part kit data 2 1 1 [5, 80, 264] (win p32_21 0 18) 326257055027601297449139451731364870960897822030847 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_21_18_34 : part kit data 2 1 1 [5, 80, 264] (win p32_21 18 16) 271515319132189931609469091523634327056584783060975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_21Join_0_34 : part kit data 2 1 1 [5, 80, 264] (win p32_21 0 34) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=16) block3211_21_0_18 block3211_21_18_34 (by decide +kernel)
theorem head3211_21 : [[5, 80, 264]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_21) (n:=34) (by decide +kernel) block3211_21Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_21Unit : (win reps3 21 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 21 1 = [[5, 80, 264]] by decide +kernel]
  exact head3211_21
theorem block3211_22_0_17 : part kit data 2 1 1 [5, 192, 258] (win p32_22 0 17) 332270491209443264552144177202401486882763960221183 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_22_17_34 : part kit data 2 1 1 [5, 192, 258] (win p32_22 17 17) 371780983297687858613604474896163416674663208198079 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_22_34_39 : part kit data 2 1 1 [5, 192, 258] (win p32_22 34 5) 47892545174588320567998611682041641379267510078899 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_22Join_17_39 : part kit data 2 1 1 [5, 192, 258] (win p32_22 17 22) 372540100666968099980992306743150415934450663366591 = true :=
  splitPart (i:=17) (n:=17) (m:=5) block3211_22_17_34 block3211_22_34_39 (by decide +kernel)
theorem block3211_22Join_0_39 : part kit data 2 1 1 [5, 192, 258] (win p32_22 0 39) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=22) block3211_22_0_17 block3211_22Join_17_39 (by decide +kernel)
theorem head3211_22 : [[5, 192, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_22) (n:=39) (by decide +kernel) block3211_22Join_0_39) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_22Unit : (win reps3 22 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 22 1 = [[5, 192, 258]] by decide +kernel]
  exact head3211_22
theorem block3211_23_0_18 : part kit data 2 1 1 [17, 34, 132] (win p32_23 0 18) 88232058179860304723140633300893619152295508836351 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_23_18_29 : part kit data 2 1 1 [17, 34, 132] (win p32_23 18 11) 315176692315190445226507144568063218767488078377036 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_23Join_0_29 : part kit data 2 1 1 [17, 34, 132] (win p32_23 0 29) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=11) block3211_23_0_18 block3211_23_18_29 (by decide +kernel)
theorem head3211_23 : [[17, 34, 132]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_23) (n:=29) (by decide +kernel) block3211_23Join_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_23Unit : (win reps3 23 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 23 1 = [[17, 34, 132]] by decide +kernel]
  exact head3211_23
theorem block3211_24_0_18 : part kit data 2 1 1 [17, 34, 192] (win p32_24 0 18) 304696377591987545469201551780935083339571772768255 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_24_18_35 : part kit data 2 1 1 [17, 34, 192] (win p32_24 18 17) 373857184463524904390532299478281052222734551475803 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_24Join_0_35 : part kit data 2 1 1 [17, 34, 192] (win p32_24 0 35) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=17) block3211_24_0_18 block3211_24_18_35 (by decide +kernel)
theorem head3211_24 : [[17, 34, 192]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_24) (n:=35) (by decide +kernel) block3211_24Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_24Unit : (win reps3 24 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 24 1 = [[17, 34, 192]] by decide +kernel]
  exact head3211_24

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_25_0_18 : part kit data 2 1 1 [17, 34, 260] (win p32_25 0 18) 182924598639698331883264553204515999511791200616447 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_25_18_30 : part kit data 2 1 1 [17, 34, 260] (win p32_25 18 12) 366788907194228669884591063493224723872660800010227 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_25Join_0_30 : part kit data 2 1 1 [17, 34, 260] (win p32_25 0 30) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=12) block3211_25_0_18 block3211_25_18_30 (by decide +kernel)
theorem head3211_25 : [[17, 34, 260]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_25) (n:=30) (by decide +kernel) block3211_25Join_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_25Unit : (win reps3 25 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 25 1 = [[17, 34, 260]] by decide +kernel]
  exact head3211_25
theorem block3211_26_0_18 : part kit data 2 1 1 [17, 36, 66] (win p32_26 0 18) 244316971667623248098484485831001588416659374702591 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_26_18_29 : part kit data 2 1 1 [17, 36, 66] (win p32_26 18 11) 137135466593391758015211194307525176983471063497423 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_26Join_0_29 : part kit data 2 1 1 [17, 36, 66] (win p32_26 0 29) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=11) block3211_26_0_18 block3211_26_18_29 (by decide +kernel)
theorem head3211_26 : [[17, 36, 66]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_26) (n:=29) (by decide +kernel) block3211_26Join_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_26Unit : (win reps3 26 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 26 1 = [[17, 36, 66]] by decide +kernel]
  exact head3211_26
theorem block3211_27_0_17 : part kit data 2 1 1 [17, 36, 192] (win p32_27 0 17) 268813270432138761522293978420701239223898177114095 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_27_17_26 : part kit data 2 1 1 [17, 36, 192] (win p32_27 17 9) 339177120450520783780932078603965539842665068100759 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_27Join_0_26 : part kit data 2 1 1 [17, 36, 192] (win p32_27 0 26) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=9) block3211_27_0_17 block3211_27_17_26 (by decide +kernel)
theorem head3211_27 : [[17, 36, 192]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_27) (n:=26) (by decide +kernel) block3211_27Join_0_26) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_27Unit : (win reps3 27 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 27 1 = [[17, 36, 192]] by decide +kernel]
  exact head3211_27
theorem block3211_28_0_18 : part kit data 2 1 1 [17, 36, 258] (win p32_28 0 18) 361600783280804533882586621969112025807676724117503 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_28_18_28 : part kit data 2 1 1 [17, 36, 258] (win p32_28 18 10) 250996768016571472055327097168907454593276636664721 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_28Join_0_28 : part kit data 2 1 1 [17, 36, 258] (win p32_28 0 28) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=10) block3211_28_0_18 block3211_28_18_28 (by decide +kernel)
theorem head3211_28 : [[17, 36, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_28) (n:=28) (by decide +kernel) block3211_28Join_0_28) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_28Unit : (win reps3 28 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 28 1 = [[17, 36, 258]] by decide +kernel]
  exact head3211_28
theorem block3211_29_0_18 : part kit data 2 1 1 [17, 66, 132] (win p32_29 0 18) 197426873619981224029701804749610442173345221771255 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_29_18_35 : part kit data 2 1 1 [17, 66, 132] (win p32_29 18 17) 182660921457160329335979805121990430155740308143227 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_29Join_0_35 : part kit data 2 1 1 [17, 66, 132] (win p32_29 0 35) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=17) block3211_29_0_18 block3211_29_18_35 (by decide +kernel)
theorem head3211_29 : [[17, 66, 132]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_29) (n:=35) (by decide +kernel) block3211_29Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_29Unit : (win reps3 29 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 29 1 = [[17, 66, 132]] by decide +kernel]
  exact head3211_29

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_30_0_17 : part kit data 2 1 1 [17, 66, 160] (win p32_30 0 17) 206550185706594979797459211400650286044505008177151 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_30_17_34 : part kit data 2 1 1 [17, 66, 160] (win p32_30 17 17) 113883456980586288739335058022852558236295170452349 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_30_34_40 : part kit data 2 1 1 [17, 66, 160] (win p32_30 34 6) 179791229964390891335303606386889093335052612094051 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_30Join_17_40 : part kit data 2 1 1 [17, 66, 160] (win p32_30 17 23) 186962129615562859530325291570436358579733624875903 = true :=
  splitPart (i:=17) (n:=17) (m:=6) block3211_30_17_34 block3211_30_34_40 (by decide +kernel)
theorem block3211_30Join_0_40 : part kit data 2 1 1 [17, 66, 160] (win p32_30 0 40) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=23) block3211_30_0_17 block3211_30Join_17_40 (by decide +kernel)
theorem head3211_30 : [[17, 66, 160]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_30) (n:=40) (by decide +kernel) block3211_30Join_0_40) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_30Unit : (win reps3 30 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 30 1 = [[17, 66, 160]] by decide +kernel]
  exact head3211_30
theorem block3211_31_0_17 : part kit data 2 1 1 [17, 66, 260] (win p32_31 0 17) 142662147208249559373242694330742417865789779475839 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_31_17_35 : part kit data 2 1 1 [17, 66, 260] (win p32_31 17 18) 210296360641680693392568556031951086705145252264439 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_31_35_37 : part kit data 2 1 1 [17, 66, 260] (win p32_31 35 2) 31422340966770109775780082978158825950645869094489 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_31Join_17_37 : part kit data 2 1 1 [17, 66, 260] (win p32_31 17 20) 233680386838975140083827520174508816284232528805887 = true :=
  splitPart (i:=17) (n:=18) (m:=2) block3211_31_17_35 block3211_31_35_37 (by decide +kernel)
theorem block3211_31Join_0_37 : part kit data 2 1 1 [17, 66, 260] (win p32_31 0 37) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=20) block3211_31_0_17 block3211_31Join_17_37 (by decide +kernel)
theorem head3211_31 : [[17, 66, 260]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_31) (n:=37) (by decide +kernel) block3211_31Join_0_37) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_31Unit : (win reps3 31 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 31 1 = [[17, 66, 260]] by decide +kernel]
  exact head3211_31
theorem block3211_32_0_19 : part kit data 2 1 1 [17, 132, 258] (win p32_32 0 19) 280311067448008956865998999011440304732489828532223 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_32_19_30 : part kit data 2 1 1 [17, 132, 258] (win p32_32 19 11) 328096132013705481897359580106548649134128209821211 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_32Join_0_30 : part kit data 2 1 1 [17, 132, 258] (win p32_32 0 30) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=19) (m:=11) block3211_32_0_19 block3211_32_19_30 (by decide +kernel)
theorem head3211_32 : [[17, 132, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_32) (n:=30) (by decide +kernel) block3211_32Join_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_32Unit : (win reps3 32 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 32 1 = [[17, 132, 258]] by decide +kernel]
  exact head3211_32
theorem block3211_33_0_17 : part kit data 2 1 1 [17, 132, 264] (win p32_33 0 17) 346479719916288817778747986587385755904090654343167 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_33_17_33 : part kit data 2 1 1 [17, 132, 264] (win p32_33 17 16) 190490567981442616750042568100551480453758588811710 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_33_33_38 : part kit data 2 1 1 [17, 132, 264] (win p32_33 33 5) 27375235168332363319432930606719200234949834076954 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_33Join_17_38 : part kit data 2 1 1 [17, 132, 264] (win p32_33 17 21) 214839948836896379323659406687242400866679092411326 = true :=
  splitPart (i:=17) (n:=16) (m:=5) block3211_33_17_33 block3211_33_33_38 (by decide +kernel)
theorem block3211_33Join_0_38 : part kit data 2 1 1 [17, 132, 264] (win p32_33 0 38) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=21) block3211_33_0_17 block3211_33Join_17_38 (by decide +kernel)
theorem head3211_33 : [[17, 132, 264]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_33) (n:=38) (by decide +kernel) block3211_33Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_33Unit : (win reps3 33 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 33 1 = [[17, 132, 264]] by decide +kernel]
  exact head3211_33
theorem block3211_34_0_18 : part kit data 2 1 1 [17, 160, 258] (win p32_34 0 18) 326599430210726748739419352374559734882125695942655 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_34_18_34 : part kit data 2 1 1 [17, 160, 258] (win p32_34 18 16) 338682128078497385222331607742909762865511781168861 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_34Join_0_34 : part kit data 2 1 1 [17, 160, 258] (win p32_34 0 34) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=16) block3211_34_0_18 block3211_34_18_34 (by decide +kernel)
theorem head3211_34 : [[17, 160, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_34) (n:=34) (by decide +kernel) block3211_34Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_34Unit : (win reps3 34 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 34 1 = [[17, 160, 258]] by decide +kernel]
  exact head3211_34

end EFL13M33Three.QuadNine.OddFour.Tables.Y3
set_option Elab.async false

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_35_0_18 : part kit data 2 1 1 [17, 160, 260] (win p32_35 0 18) 280104492490559772305985133052311931060467269630847 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_35_18_34 : part kit data 2 1 1 [17, 160, 260] (win p32_35 18 16) 127661301615708969690502690674845040765624420398493 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_35Join_0_34 : part kit data 2 1 1 [17, 160, 260] (win p32_35 0 34) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=16) block3211_35_0_18 block3211_35_18_34 (by decide +kernel)
theorem head3211_35 : [[17, 160, 260]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_35) (n:=34) (by decide +kernel) block3211_35Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_35Unit : (win reps3 35 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 35 1 = [[17, 160, 260]] by decide +kernel]
  exact head3211_35
theorem block3211_36_0_19 : part kit data 2 1 1 [17, 192, 258] (win p32_36 0 19) 373484470589393084344485413263549521922312856666111 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_36_19_32 : part kit data 2 1 1 [17, 192, 258] (win p32_36 19 13) 145350751536046866727017065726660077563163774567827 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_36Join_0_32 : part kit data 2 1 1 [17, 192, 258] (win p32_36 0 32) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=19) (m:=13) block3211_36_0_19 block3211_36_19_32 (by decide +kernel)
theorem head3211_36 : [[17, 192, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_36) (n:=32) (by decide +kernel) block3211_36Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_36Unit : (win reps3 36 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 36 1 = [[17, 192, 258]] by decide +kernel]
  exact head3211_36
theorem block3211_37_0_18 : part kit data 2 1 1 [17, 192, 260] (win p32_37 0 18) 173748294270005212472437454828408017651308603373567 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_37_18_35 : part kit data 2 1 1 [17, 192, 260] (win p32_37 18 17) 321570571125447419437916566435484423048708518493047 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_37_35_41 : part kit data 2 1 1 [17, 192, 260] (win p32_37 35 6) 118523286957364018792169449838225682699262076440991 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_37Join_18_41 : part kit data 2 1 1 [17, 192, 260] (win p32_37 18 23) 323173727096291351967570698534679513916594863406079 = true :=
  splitPart (i:=18) (n:=17) (m:=6) block3211_37_18_35 block3211_37_35_41 (by decide +kernel)
theorem block3211_37Join_0_41 : part kit data 2 1 1 [17, 192, 260] (win p32_37 0 41) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=23) block3211_37_0_18 block3211_37Join_18_41 (by decide +kernel)
theorem head3211_37 : [[17, 192, 260]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_37) (n:=41) (by decide +kernel) block3211_37Join_0_41) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_37Unit : (win reps3 37 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 37 1 = [[17, 192, 260]] by decide +kernel]
  exact head3211_37
theorem block3211_38_0_18 : part kit data 2 1 1 [20, 33, 66] (win p32_38 0 18) 57224067858352899044169848859833270439929463176191 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_38_18_33 : part kit data 2 1 1 [20, 33, 66] (win p32_38 18 15) 324234789524751177002251891859664241659936412513397 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_38Join_0_33 : part kit data 2 1 1 [20, 33, 66] (win p32_38 0 33) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=15) block3211_38_0_18 block3211_38_18_33 (by decide +kernel)
theorem head3211_38 : [[20, 33, 66]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_38) (n:=33) (by decide +kernel) block3211_38Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_38Unit : (win reps3 38 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 38 1 = [[20, 33, 66]] by decide +kernel]
  exact head3211_38
theorem block3211_39_0_15 : part kit data 2 1 1 [20, 33, 192] (win p32_39 0 15) 268224852044335188329928368977892645169274438938607 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_39_15_33 : part kit data 2 1 1 [20, 33, 192] (win p32_39 15 18) 339716999890475729286044076346163434182050702389919 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_39_33_36 : part kit data 2 1 1 [20, 33, 192] (win p32_39 33 3) 283602780995590009654023548567645915463338013302784 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_39Join_15_36 : part kit data 2 1 1 [20, 33, 192] (win p32_39 15 21) 342708522819990545047407724467607452424300296106655 = true :=
  splitPart (i:=15) (n:=18) (m:=3) block3211_39_15_33 block3211_39_33_36 (by decide +kernel)
theorem block3211_39Join_0_36 : part kit data 2 1 1 [20, 33, 192] (win p32_39 0 36) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=15) (m:=21) block3211_39_0_15 block3211_39Join_15_36 (by decide +kernel)
theorem head3211_39 : [[20, 33, 192]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_39) (n:=36) (by decide +kernel) block3211_39Join_0_36) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_39Unit : (win reps3 39 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 39 1 = [[20, 33, 192]] by decide +kernel]
  exact head3211_39

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_40_0_18 : part kit data 2 1 1 [20, 33, 258] (win p32_40 0 18) 184787161967588049469106162379936194585288398340091 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_40_18_27 : part kit data 2 1 1 [20, 33, 258] (win p32_40 18 9) 265776023660001995842021403651012341928876240776117 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_40Join_0_27 : part kit data 2 1 1 [20, 33, 258] (win p32_40 0 27) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=9) block3211_40_0_18 block3211_40_18_27 (by decide +kernel)
theorem head3211_40 : [[20, 33, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_40) (n:=27) (by decide +kernel) block3211_40Join_0_27) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_40Unit : (win reps3 40 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 40 1 = [[20, 33, 258]] by decide +kernel]
  exact head3211_40
theorem block3211_41_0_18 : part kit data 2 1 1 [20, 65, 136] (win p32_41 0 18) 171585645237773547085485250858315283932766942461951 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_41_18_32 : part kit data 2 1 1 [20, 65, 136] (win p32_41 18 14) 297767616983460493662309707274228044704085892125213 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_41Join_0_32 : part kit data 2 1 1 [20, 65, 136] (win p32_41 0 32) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=14) block3211_41_0_18 block3211_41_18_32 (by decide +kernel)
theorem head3211_41 : [[20, 65, 136]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_41) (n:=32) (by decide +kernel) block3211_41Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_41Unit : (win reps3 41 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 41 1 = [[20, 65, 136]] by decide +kernel]
  exact head3211_41
theorem block3211_42_0_17 : part kit data 2 1 1 [20, 65, 160] (win p32_42 0 17) 58220036858802998166638092489564538259369357213695 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_42_17_29 : part kit data 2 1 1 [20, 65, 160] (win p32_42 17 12) 326159893144267564869518875731187811064761464809629 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_42Join_0_29 : part kit data 2 1 1 [20, 65, 160] (win p32_42 0 29) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=12) block3211_42_0_17 block3211_42_17_29 (by decide +kernel)
theorem head3211_42 : [[20, 65, 160]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_42) (n:=29) (by decide +kernel) block3211_42Join_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_42Unit : (win reps3 42 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 42 1 = [[20, 65, 160]] by decide +kernel]
  exact head3211_42
theorem block3211_43_0_17 : part kit data 2 1 1 [20, 65, 258] (win p32_43 0 17) 67294791406149507767018666846962098491564501235445 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_43_17_32 : part kit data 2 1 1 [20, 65, 258] (win p32_43 17 15) 368298356015662130982349324410067466254516058332479 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_43Join_0_32 : part kit data 2 1 1 [20, 65, 258] (win p32_43 0 32) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=15) block3211_43_0_17 block3211_43_17_32 (by decide +kernel)
theorem head3211_43 : [[20, 65, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_43) (n:=32) (by decide +kernel) block3211_43Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_43Unit : (win reps3 43 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 43 1 = [[20, 65, 258]] by decide +kernel]
  exact head3211_43
theorem block3211_44_0_17 : part kit data 2 1 1 [20, 65, 264] (win p32_44 0 17) 336964619017364261841615651565364902797180491661307 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_44_17_33 : part kit data 2 1 1 [20, 65, 264] (win p32_44 17 16) 224997034571804670590486896950074317009745472372637 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_44Join_0_33 : part kit data 2 1 1 [20, 65, 264] (win p32_44 0 33) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=16) block3211_44_0_17 block3211_44_17_33 (by decide +kernel)
theorem head3211_44 : [[20, 65, 264]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_44) (n:=33) (by decide +kernel) block3211_44Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_44Unit : (win reps3 44 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 44 1 = [[20, 65, 264]] by decide +kernel]
  exact head3211_44

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_45_0_18 : part kit data 2 1 1 [20, 136, 257] (win p32_45 0 18) 175293378578580234859734251975200041612127995166719 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_45_18_33 : part kit data 2 1 1 [20, 136, 257] (win p32_45 18 15) 223880688966843837489779374278638082005913514046297 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_45Join_0_33 : part kit data 2 1 1 [20, 136, 257] (win p32_45 0 33) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=15) block3211_45_0_18 block3211_45_18_33 (by decide +kernel)
theorem head3211_45 : [[20, 136, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_45) (n:=33) (by decide +kernel) block3211_45Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_45Unit : (win reps3 45 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 45 1 = [[20, 136, 257]] by decide +kernel]
  exact head3211_45
theorem block3211_46_0_18 : part kit data 2 1 1 [20, 160, 257] (win p32_46 0 18) 280585161534460961458441536845202010867885739601911 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_46_18_32 : part kit data 2 1 1 [20, 160, 257] (win p32_46 18 14) 133066912328654502548420354386441058384818729111853 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_46Join_0_32 : part kit data 2 1 1 [20, 160, 257] (win p32_46 0 32) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=14) block3211_46_0_18 block3211_46_18_32 (by decide +kernel)
theorem head3211_46 : [[20, 160, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_46) (n:=32) (by decide +kernel) block3211_46Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_46Unit : (win reps3 46 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 46 1 = [[20, 160, 257]] by decide +kernel]
  exact head3211_46
theorem block3211_47_0_18 : part kit data 2 1 1 [20, 160, 264] (win p32_47 0 18) 280379775908108118753268230056642712597375561236447 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_47_18_24 : part kit data 2 1 1 [20, 160, 264] (win p32_47 18 6) 106932075043387108206117941654431592632801117012776 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_47Join_0_24 : part kit data 2 1 1 [20, 160, 264] (win p32_47 0 24) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=6) block3211_47_0_18 block3211_47_18_24 (by decide +kernel)
theorem head3211_47 : [[20, 160, 264]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_47) (n:=24) (by decide +kernel) block3211_47Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_47Unit : (win reps3 47 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 47 1 = [[20, 160, 264]] by decide +kernel]
  exact head3211_47
theorem block3211_48_0_16 : part kit data 2 1 1 [20, 192, 257] (win p32_48 0 16) 268586830760322908351753659822507269657593443254271 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_48_16_32 : part kit data 2 1 1 [20, 192, 257] (win p32_48 16 16) 25074053670253332991304558849041465852079027152423 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_48_32_40 : part kit data 2 1 1 [20, 192, 257] (win p32_48 32 8) 364791364378784339163109055372481953307184457610825 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_48Join_16_40 : part kit data 2 1 1 [20, 192, 257] (win p32_48 16 24) 364974173628213474890373719158506382777690338784879 = true :=
  splitPart (i:=16) (n:=16) (m:=8) block3211_48_16_32 block3211_48_32_40 (by decide +kernel)
theorem block3211_48Join_0_40 : part kit data 2 1 1 [20, 192, 257] (win p32_48 0 40) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=16) (m:=24) block3211_48_0_16 block3211_48Join_16_40 (by decide +kernel)
theorem head3211_48 : [[20, 192, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_48) (n:=40) (by decide +kernel) block3211_48Join_0_40) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_48Unit : (win reps3 48 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 48 1 = [[20, 192, 257]] by decide +kernel]
  exact head3211_48
theorem block3211_49_0_17 : part kit data 2 1 1 [20, 192, 264] (win p32_49 0 17) 259136651645945620371918924189582616332480060061679 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_49_17_34 : part kit data 2 1 1 [20, 192, 264] (win p32_49 17 17) 325463993879655313237754984669233774814446884888447 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_49_34_35 : part kit data 2 1 1 [20, 192, 264] (win p32_49 34 1) 189998168230044733261063927994431258504608700432384 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_49Join_17_35 : part kit data 2 1 1 [20, 192, 264] (win p32_49 17 18) 325466859879306991213218447915909181871725491396479 = true :=
  splitPart (i:=17) (n:=17) (m:=1) block3211_49_17_34 block3211_49_34_35 (by decide +kernel)
theorem block3211_49Join_0_35 : part kit data 2 1 1 [20, 192, 264] (win p32_49 0 35) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=18) block3211_49_0_17 block3211_49Join_17_35 (by decide +kernel)
theorem head3211_49 : [[20, 192, 264]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_49) (n:=35) (by decide +kernel) block3211_49Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_49Unit : (win reps3 49 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 49 1 = [[20, 192, 264]] by decide +kernel]
  exact head3211_49

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_50_0_18 : part kit data 2 1 1 [48, 65, 132] (win p32_50 0 18) 214824226810236031996313498062727400639505197170174 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_50_18_34 : part kit data 2 1 1 [48, 65, 132] (win p32_50 18 16) 163476343012882963755134372780355971951831828601757 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_50Join_0_34 : part kit data 2 1 1 [48, 65, 132] (win p32_50 0 34) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=16) block3211_50_0_18 block3211_50_18_34 (by decide +kernel)
theorem head3211_50 : [[48, 65, 132]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_50) (n:=34) (by decide +kernel) block3211_50Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_50Unit : (win reps3 50 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 50 1 = [[48, 65, 132]] by decide +kernel]
  exact head3211_50
theorem block3211_51_0_16 : part kit data 2 1 1 [48, 65, 258] (win p32_51 0 16) 61811572531617573412645608634790134268146904719359 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_51_16_34 : part kit data 2 1 1 [48, 65, 258] (win p32_51 16 18) 308085363564919657223142940104357623502862603233655 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_51_34_38 : part kit data 2 1 1 [48, 65, 258] (win p32_51 34 4) 7627212851738407900242137019143244498308868079622 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_51Join_16_38 : part kit data 2 1 1 [48, 65, 258] (win p32_51 16 22) 315666903308573757649699423452694658141675075643767 = true :=
  splitPart (i:=16) (n:=18) (m:=4) block3211_51_16_34 block3211_51_34_38 (by decide +kernel)
theorem block3211_51Join_0_38 : part kit data 2 1 1 [48, 65, 258] (win p32_51 0 38) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=16) (m:=22) block3211_51_0_16 block3211_51Join_16_38 (by decide +kernel)
theorem head3211_51 : [[48, 65, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_51) (n:=38) (by decide +kernel) block3211_51Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_51Unit : (win reps3 51 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 51 1 = [[48, 65, 258]] by decide +kernel]
  exact head3211_51
theorem block3211_52_0_18 : part kit data 2 1 1 [48, 65, 260] (win p32_52 0 18) 96181761709440491797041427726096742579244360523775 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_52_18_36 : part kit data 2 1 1 [48, 65, 260] (win p32_52 18 18) 185894702329739729137004288274398073178075403624989 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_52_36_37 : part kit data 2 1 1 [48, 65, 260] (win p32_52 36 1) 187072211680024565590853707564538883860966387220480 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_52Join_18_37 : part kit data 2 1 1 [48, 65, 260] (win p32_52 18 19) 372966911908095323436263381001392813816020086006301 = true :=
  splitPart (i:=18) (n:=18) (m:=1) block3211_52_18_36 block3211_52_36_37 (by decide +kernel)
theorem block3211_52Join_0_37 : part kit data 2 1 1 [48, 65, 260] (win p32_52 0 37) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=19) block3211_52_0_18 block3211_52Join_18_37 (by decide +kernel)
theorem head3211_52 : [[48, 65, 260]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_52) (n:=37) (by decide +kernel) block3211_52Join_0_37) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_52Unit : (win reps3 52 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 52 1 = [[48, 65, 260]] by decide +kernel]
  exact head3211_52
theorem block3211_53_0_18 : part kit data 2 1 1 [48, 192, 257] (win p32_53 0 18) 368920970968460233409604345232383509660847704112511 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_53_18_30 : part kit data 2 1 1 [48, 192, 257] (win p32_53 18 12) 28812999462144136294293138312879505024030045136621 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_53Join_0_30 : part kit data 2 1 1 [48, 192, 257] (win p32_53 0 30) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=12) block3211_53_0_18 block3211_53_18_30 (by decide +kernel)
theorem head3211_53 : [[48, 192, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_53) (n:=30) (by decide +kernel) block3211_53Join_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_53Unit : (win reps3 53 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 53 1 = [[48, 192, 257]] by decide +kernel]
  exact head3211_53
theorem block3211_54_0_17 : part kit data 2 1 1 [65, 132, 258] (win p32_54 0 17) 87399489353633765821520299769149677314119013732285 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_54_17_33 : part kit data 2 1 1 [65, 132, 258] (win p32_54 17 16) 97162202995864682846845170945054969084285024303861 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_54_33_36 : part kit data 2 1 1 [65, 132, 258] (win p32_54 33 3) 195891175053390206079217810690373674156094939857546 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_54Join_17_36 : part kit data 2 1 1 [65, 132, 258] (win p32_54 17 19) 290084701040846557965296339128618351564519184235263 = true :=
  splitPart (i:=17) (n:=16) (m:=3) block3211_54_17_33 block3211_54_33_36 (by decide +kernel)
theorem block3211_54Join_0_36 : part kit data 2 1 1 [65, 132, 258] (win p32_54 0 36) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=19) block3211_54_0_17 block3211_54Join_17_36 (by decide +kernel)
theorem head3211_54 : [[65, 132, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_54) (n:=36) (by decide +kernel) block3211_54Join_0_36) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_54Unit : (win reps3 54 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 54 1 = [[65, 132, 258]] by decide +kernel]
  exact head3211_54

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_55_0_17 : part kit data 2 1 1 [65, 160, 258] (win p32_55 0 17) 114419282186855995733036835498586147241010191597567 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_55_17_31 : part kit data 2 1 1 [65, 160, 258] (win p32_55 17 14) 280602247735442275564075808109301938438900628003769 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_55Join_0_31 : part kit data 2 1 1 [65, 160, 258] (win p32_55 0 31) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=14) block3211_55_0_17 block3211_55_17_31 (by decide +kernel)
theorem head3211_55 : [[65, 160, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_55) (n:=31) (by decide +kernel) block3211_55Join_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_55Unit : (win reps3 55 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 55 1 = [[65, 160, 258]] by decide +kernel]
  exact head3211_55
theorem block3211_56_0_17 : part kit data 2 1 1 [65, 160, 260] (win p32_56 0 17) 209081674485334094687597444406431282495108901696635 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_56_17_35 : part kit data 2 1 1 [65, 160, 260] (win p32_56 17 18) 186622079832897140058430478108268152030083812269053 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_56_35_38 : part kit data 2 1 1 [65, 160, 260] (win p32_56 35 3) 10600169931981053980194561586372008874710383723045 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_56Join_17_38 : part kit data 2 1 1 [65, 160, 260] (win p32_56 17 21) 186991737333757127394665580103664283114604387474429 = true :=
  splitPart (i:=17) (n:=18) (m:=3) block3211_56_17_35 block3211_56_35_38 (by decide +kernel)
theorem block3211_56Join_0_38 : part kit data 2 1 1 [65, 160, 260] (win p32_56 0 38) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=21) block3211_56_0_17 block3211_56Join_17_38 (by decide +kernel)
theorem head3211_56 : [[65, 160, 260]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_56) (n:=38) (by decide +kernel) block3211_56Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_56Unit : (win reps3 56 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 56 1 = [[65, 160, 260]] by decide +kernel]
  exact head3211_56
theorem block3211_57_0_17 : part kit data 2 1 1 [80, 160, 257] (win p32_57 0 17) 69318517983556012664526243722943249834511060434941 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_57_17_32 : part kit data 2 1 1 [80, 160, 257] (win p32_57 17 15) 373547801005258618838034081012770514845421866301423 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_57Join_0_32 : part kit data 2 1 1 [80, 160, 257] (win p32_57 0 32) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=15) block3211_57_0_17 block3211_57_17_32 (by decide +kernel)
theorem head3211_57 : [[80, 160, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_57) (n:=32) (by decide +kernel) block3211_57Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_57Unit : (win reps3 57 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 57 1 = [[80, 160, 257]] by decide +kernel]
  exact head3211_57

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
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
theorem book3211Join_21_23 : (win reps3 21 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=21) (n:=1) (m:=1) head3211_21Unit head3211_22Unit
theorem book3211Join_23_25 : (win reps3 23 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=23) (n:=1) (m:=1) head3211_23Unit head3211_24Unit
theorem book3211Join_21_25 : (win reps3 21 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=21) (n:=2) (m:=2) book3211Join_21_23 book3211Join_23_25
theorem book3211Join_25_27 : (win reps3 25 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=25) (n:=1) (m:=1) head3211_25Unit head3211_26Unit
theorem book3211Join_27_29 : (win reps3 27 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=27) (n:=1) (m:=1) head3211_27Unit head3211_28Unit
theorem book3211Join_25_29 : (win reps3 25 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=25) (n:=2) (m:=2) book3211Join_25_27 book3211Join_27_29
theorem book3211Join_21_29 : (win reps3 21 8).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=21) (n:=4) (m:=4) book3211Join_21_25 book3211Join_25_29
theorem book3211Join_14_29 : (win reps3 14 15).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=14) (n:=7) (m:=8) book3211Join_14_21 book3211Join_21_29
theorem book3211Join_0_29 : (win reps3 0 29).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=14) (m:=15) book3211Join_0_14 book3211Join_14_29
theorem book3211Join_30_32 : (win reps3 30 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=30) (n:=1) (m:=1) head3211_30Unit head3211_31Unit
theorem book3211Join_29_32 : (win reps3 29 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=29) (n:=1) (m:=2) head3211_29Unit book3211Join_30_32
theorem book3211Join_32_34 : (win reps3 32 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=32) (n:=1) (m:=1) head3211_32Unit head3211_33Unit
theorem book3211Join_34_36 : (win reps3 34 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=34) (n:=1) (m:=1) head3211_34Unit head3211_35Unit
theorem book3211Join_32_36 : (win reps3 32 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=32) (n:=2) (m:=2) book3211Join_32_34 book3211Join_34_36
theorem book3211Join_29_36 : (win reps3 29 7).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=29) (n:=3) (m:=4) book3211Join_29_32 book3211Join_32_36
theorem book3211Join_37_39 : (win reps3 37 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=37) (n:=1) (m:=1) head3211_37Unit head3211_38Unit
theorem book3211Join_36_39 : (win reps3 36 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=36) (n:=1) (m:=2) head3211_36Unit book3211Join_37_39
theorem book3211Join_39_41 : (win reps3 39 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=39) (n:=1) (m:=1) head3211_39Unit head3211_40Unit
theorem book3211Join_41_43 : (win reps3 41 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=41) (n:=1) (m:=1) head3211_41Unit head3211_42Unit
theorem book3211Join_39_43 : (win reps3 39 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=39) (n:=2) (m:=2) book3211Join_39_41 book3211Join_41_43
theorem book3211Join_36_43 : (win reps3 36 7).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=36) (n:=3) (m:=4) book3211Join_36_39 book3211Join_39_43
theorem book3211Join_29_43 : (win reps3 29 14).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=29) (n:=7) (m:=7) book3211Join_29_36 book3211Join_36_43
theorem book3211Join_44_46 : (win reps3 44 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=44) (n:=1) (m:=1) head3211_44Unit head3211_45Unit
theorem book3211Join_43_46 : (win reps3 43 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=43) (n:=1) (m:=2) head3211_43Unit book3211Join_44_46
theorem book3211Join_46_48 : (win reps3 46 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=46) (n:=1) (m:=1) head3211_46Unit head3211_47Unit
theorem book3211Join_48_50 : (win reps3 48 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=48) (n:=1) (m:=1) head3211_48Unit head3211_49Unit
theorem book3211Join_46_50 : (win reps3 46 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=46) (n:=2) (m:=2) book3211Join_46_48 book3211Join_48_50
theorem book3211Join_43_50 : (win reps3 43 7).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=43) (n:=3) (m:=4) book3211Join_43_46 book3211Join_46_50
theorem book3211Join_50_52 : (win reps3 50 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=50) (n:=1) (m:=1) head3211_50Unit head3211_51Unit
theorem book3211Join_52_54 : (win reps3 52 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=52) (n:=1) (m:=1) head3211_52Unit head3211_53Unit
theorem book3211Join_50_54 : (win reps3 50 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=50) (n:=2) (m:=2) book3211Join_50_52 book3211Join_52_54
theorem book3211Join_54_56 : (win reps3 54 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=54) (n:=1) (m:=1) head3211_54Unit head3211_55Unit
theorem book3211Join_56_58 : (win reps3 56 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=56) (n:=1) (m:=1) head3211_56Unit head3211_57Unit
theorem book3211Join_54_58 : (win reps3 54 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=54) (n:=2) (m:=2) book3211Join_54_56 book3211Join_56_58
theorem book3211Join_50_58 : (win reps3 50 8).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=50) (n:=4) (m:=4) book3211Join_50_54 book3211Join_54_58
theorem book3211Join_43_58 : (win reps3 43 15).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=43) (n:=7) (m:=8) book3211Join_43_50 book3211Join_50_58
theorem book3211Join_29_58 : (win reps3 29 29).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=29) (n:=14) (m:=15) book3211Join_29_43 book3211Join_43_58
theorem book3211Join_0_58 : (win reps3 0 58).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=29) (m:=29) book3211Join_0_29 book3211Join_29_58
theorem book3211 : (kit.heads 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  endAll (xs:=reps3) (n:=58) (by decide +kernel) book3211Join_0_58

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_0_0_11 : part kit data 2 2 1 [5, 10] (win p22_0 0 11) 34630470049356445945539033186394774306214925291493 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_0_11_22 : part kit data 2 2 1 [5, 10] (win p22_0 11 11) 339503958373505760044473983304040986688335943055227 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_0_22_23 : part kit data 2 2 1 [5, 10] (win p22_0 22 1) 11417981541647679048466287755595961108280640129 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_0Join_11_23 : part kit data 2 2 1 [5, 10] (win p22_0 11 12) 339515376355047407723522449591796582649444223694843 = true :=
  splitPart (i:=11) (n:=11) (m:=1) block2221_0_11_22 block2221_0_22_23 (by decide +kernel)
theorem block2221_0Join_0_23 : part kit data 2 2 1 [5, 10] (win p22_0 0 23) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=11) (m:=12) block2221_0_0_11 block2221_0Join_11_23 (by decide +kernel)
theorem head2221_0 : [[5, 10]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_0) (n:=23) (by decide +kernel) block2221_0Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_0Unit : (win reps2 0 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 0 1 = [[5, 10]] by decide +kernel]
  exact head2221_0
theorem block2221_1_0_11 : part kit data 2 2 1 [5, 18] (win p22_1 0 11) 191641359241112093798381419134411829464544044012506 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_1_11_23 : part kit data 2 2 1 [5, 18] (win p22_1 11 12) 181772306831248531886257965444923418844883518860991 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_1_23_24 : part kit data 2 2 1 [5, 18] (win p22_1 23 1) 730753084350521375523739640809984632264803221762 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_1Join_11_24 : part kit data 2 2 1 [5, 18] (win p22_1 11 13) 182503059915599053261781705084405237903841234366399 = true :=
  splitPart (i:=11) (n:=12) (m:=1) block2221_1_11_23 block2221_1_23_24 (by decide +kernel)
theorem block2221_1Join_0_24 : part kit data 2 2 1 [5, 18] (win p22_1 0 24) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=11) (m:=13) block2221_1_0_11 block2221_1Join_11_24 (by decide +kernel)
theorem head2221_1 : [[5, 18]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_1) (n:=24) (by decide +kernel) block2221_1Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_1Unit : (win reps2 1 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 1 1 = [[5, 18]] by decide +kernel]
  exact head2221_1
theorem block2221_2_0_12 : part kit data 2 2 1 [5, 24] (win p22_2 0 12) 149157992986480744264112514723098874912602059541373 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_2_12_22 : part kit data 2 2 1 [5, 24] (win p22_2 12 10) 224302964081771727824813544396341434174085365135310 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_2_22_23 : part kit data 2 2 1 [5, 24] (win p22_2 22 1) 730750818665451460369493017845399474952783003654 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_2Join_12_23 : part kit data 2 2 1 [5, 24] (win p22_2 12 11) 225033714900437179285183037413001628090502495762382 = true :=
  splitPart (i:=12) (n:=10) (m:=1) block2221_2_12_22 block2221_2_22_23 (by decide +kernel)
theorem block2221_2Join_0_23 : part kit data 2 2 1 [5, 24] (win p22_2 0 23) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=12) (m:=11) block2221_2_0_12 block2221_2Join_12_23 (by decide +kernel)
theorem head2221_2 : [[5, 24]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_2) (n:=23) (by decide +kernel) block2221_2Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_2Unit : (win reps2 2 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 2 1 = [[5, 24]] by decide +kernel]
  exact head2221_2
theorem block2221_3_0_10 : part kit data 2 2 1 [5, 48] (win p22_3 0 10) 301821966070293773183149629549720696842305639612391 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_3_10_22 : part kit data 2 2 1 [5, 48] (win p22_3 10 12) 89861989186422848830089002255082743031623223287679 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_3Join_0_22 : part kit data 2 2 1 [5, 48] (win p22_3 0 22) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=10) (m:=12) block2221_3_0_10 block2221_3_10_22 (by decide +kernel)
theorem head2221_3 : [[5, 48]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_3) (n:=22) (by decide +kernel) block2221_3Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_3Unit : (win reps2 3 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 3 1 = [[5, 48]] by decide +kernel]
  exact head2221_3
theorem block2221_4_0_12 : part kit data 2 2 1 [5, 66] (win p22_4 0 12) 16989932858703747688890550208272525469665950469117 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_4_12_24 : part kit data 2 2 1 [5, 66] (win p22_4 12 12) 368846633206784046710687229158301580917828546426743 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_4Join_0_24 : part kit data 2 2 1 [5, 66] (win p22_4 0 24) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=12) (m:=12) block2221_4_0_12 block2221_4_12_24 (by decide +kernel)
theorem head2221_4 : [[5, 66]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_4) (n:=24) (by decide +kernel) block2221_4Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_4Unit : (win reps2 4 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 4 1 = [[5, 66]] by decide +kernel]
  exact head2221_4

end EFL13M33Three.QuadNine.OddFour.Tables.Y3
set_option Elab.async false

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_5_0_11 : part kit data 2 2 1 [5, 80] (win p22_5 0 11) 286586344968567357674121471117110992361760116175795 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_5_11_23 : part kit data 2 2 1 [5, 80] (win p22_5 11 12) 40802153397583096422860365394361334187631858420447 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_5_23_26 : part kit data 2 2 1 [5, 80] (win p22_5 23 3) 46805160835960377979513708231785968294557135148171 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_5Join_11_26 : part kit data 2 2 1 [5, 80] (win p22_5 11 15) 87593041756616414641304194577898047615136602267359 = true :=
  splitPart (i:=11) (n:=12) (m:=3) block2221_5_11_23 block2221_5_23_26 (by decide +kernel)
theorem block2221_5Join_0_26 : part kit data 2 2 1 [5, 80] (win p22_5 0 26) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=11) (m:=15) block2221_5_0_11 block2221_5Join_11_26 (by decide +kernel)
theorem head2221_5 : [[5, 80]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_5) (n:=26) (by decide +kernel) block2221_5Join_0_26) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_5Unit : (win reps2 5 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 5 1 = [[5, 80]] by decide +kernel]
  exact head2221_5
theorem block2221_6_0_11 : part kit data 2 2 1 [5, 192] (win p22_6 0 11) 316242919997938820816349433852371891747167156037503 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6_11_21 : part kit data 2 2 1 [5, 192] (win p22_6 11 10) 68737141342071618640628249544635487833647324105910 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6_21_25 : part kit data 2 2 1 [5, 192] (win p22_6 21 4) 862079907483207408555773413300330810726789944402 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6Join_11_25 : part kit data 2 2 1 [5, 192] (win p22_6 11 14) 69599221249552167593191215186150725649978654235894 = true :=
  splitPart (i:=11) (n:=10) (m:=4) block2221_6_11_21 block2221_6_21_25 (by decide +kernel)
theorem block2221_6Join_0_25 : part kit data 2 2 1 [5, 192] (win p22_6 0 25) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=11) (m:=14) block2221_6_0_11 block2221_6Join_11_25 (by decide +kernel)
theorem head2221_6 : [[5, 192]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_6) (n:=25) (by decide +kernel) block2221_6Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_6Unit : (win reps2 6 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 6 1 = [[5, 192]] by decide +kernel]
  exact head2221_6
theorem block2221_7_0_10 : part kit data 2 2 1 [5, 258] (win p22_7 0 10) 60350192838929477620521659695473199619963002432380 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_7_10_21 : part kit data 2 2 1 [5, 258] (win p22_7 10 11) 97857303654412311715694480560806792834658292750550 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_7_21_26 : part kit data 2 2 1 [5, 258] (win p22_7 21 5) 219228155853718134766036702781571429372114745265717 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_7Join_10_26 : part kit data 2 2 1 [5, 258] (win p22_7 10 16) 314159601732638669315813026679293922075428136541943 = true :=
  splitPart (i:=10) (n:=11) (m:=5) block2221_7_10_21 block2221_7_21_26 (by decide +kernel)
theorem block2221_7Join_0_26 : part kit data 2 2 1 [5, 258] (win p22_7 0 26) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=10) (m:=16) block2221_7_0_10 block2221_7Join_10_26 (by decide +kernel)
theorem head2221_7 : [[5, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_7) (n:=26) (by decide +kernel) block2221_7Join_0_26) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_7Unit : (win reps2 7 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 7 1 = [[5, 258]] by decide +kernel]
  exact head2221_7
theorem block2221_8_0_12 : part kit data 2 2 1 [17, 34] (win p22_8 0 12) 261964887086709714438858690109042400895033237136364 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_8_12_22 : part kit data 2 2 1 [17, 34] (win p22_8 12 10) 135791918769273334759119597878711101140311185202267 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_8Join_0_22 : part kit data 2 2 1 [17, 34] (win p22_8 0 22) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=12) (m:=10) block2221_8_0_12 block2221_8_12_22 (by decide +kernel)
theorem head2221_8 : [[17, 34]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_8) (n:=22) (by decide +kernel) block2221_8Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_8Unit : (win reps2 8 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 8 1 = [[17, 34]] by decide +kernel]
  exact head2221_8
theorem block2221_9_0_11 : part kit data 2 2 1 [17, 36] (win p22_9 0 11) 42938020591678872341008420573774376396493985436627 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_9_11_21 : part kit data 2 2 1 [17, 36] (win p22_9 11 10) 337052405125245084554955966236505646972571288857644 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_9Join_0_21 : part kit data 2 2 1 [17, 36] (win p22_9 0 21) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=11) (m:=10) block2221_9_0_11 block2221_9_11_21 (by decide +kernel)
theorem head2221_9 : [[17, 36]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_9) (n:=21) (by decide +kernel) block2221_9Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_9Unit : (win reps2 9 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 9 1 = [[17, 36]] by decide +kernel]
  exact head2221_9

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_10_0_13 : part kit data 2 2 1 [17, 66] (win p22_10 0 13) 23129944004484550532025487324776151217130697588095 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_10_13_22 : part kit data 2 2 1 [17, 66] (win p22_10 13 9) 356860538172180618503524542490077422337902049821312 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_10Join_0_22 : part kit data 2 2 1 [17, 66] (win p22_10 0 22) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=13) (m:=9) block2221_10_0_13 block2221_10_13_22 (by decide +kernel)
theorem head2221_10 : [[17, 66]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_10) (n:=22) (by decide +kernel) block2221_10Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_10Unit : (win reps2 10 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 10 1 = [[17, 66]] by decide +kernel]
  exact head2221_10
theorem block2221_11_0_13 : part kit data 2 2 1 [17, 132] (win p22_11 0 13) 33060406471488063903817471756920415625831269782877 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_11_13_23 : part kit data 2 2 1 [17, 132] (win p22_11 13 10) 370363296662323561476782863886302147820234837359283 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_11Join_0_23 : part kit data 2 2 1 [17, 132] (win p22_11 0 23) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=13) (m:=10) block2221_11_0_13 block2221_11_13_23 (by decide +kernel)
theorem head2221_11 : [[17, 132]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_11) (n:=23) (by decide +kernel) block2221_11Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_11Unit : (win reps2 11 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 11 1 = [[17, 132]] by decide +kernel]
  exact head2221_11
theorem block2221_12_0_12 : part kit data 2 2 1 [17, 160] (win p22_12 0 12) 350535772676538368784086186476609322337724744294412 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_12_12_21 : part kit data 2 2 1 [17, 160] (win p22_12 12 9) 45531171040828935507854743311372334953299652173811 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_12Join_0_21 : part kit data 2 2 1 [17, 160] (win p22_12 0 21) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=12) (m:=9) block2221_12_0_12 block2221_12_12_21 (by decide +kernel)
theorem head2221_12 : [[17, 160]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_12) (n:=21) (by decide +kernel) block2221_12Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_12Unit : (win reps2 12 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 12 1 = [[17, 160]] by decide +kernel]
  exact head2221_12
theorem block2221_13_0_12 : part kit data 2 2 1 [17, 192] (win p22_13 0 12) 74762802381616276071532742775772619329612938182387 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_13_12_23 : part kit data 2 2 1 [17, 192] (win p22_13 12 11) 299381616776457350453482508741414770292722130608396 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_13Join_0_23 : part kit data 2 2 1 [17, 192] (win p22_13 0 23) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=12) (m:=11) block2221_13_0_12 block2221_13_12_23 (by decide +kernel)
theorem head2221_13 : [[17, 192]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_13) (n:=23) (by decide +kernel) block2221_13Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_13Unit : (win reps2 13 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 13 1 = [[17, 192]] by decide +kernel]
  exact head2221_13
theorem block2221_14_0_12 : part kit data 2 2 1 [17, 258] (win p22_14 0 12) 19889560825954208984723480424336380867424956809215 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_14_12_24 : part kit data 2 2 1 [17, 258] (win p22_14 12 12) 354264860215001179842611645650133630165877038940160 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_14Join_0_24 : part kit data 2 2 1 [17, 258] (win p22_14 0 24) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=12) (m:=12) block2221_14_0_12 block2221_14_12_24 (by decide +kernel)
theorem head2221_14 : [[17, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_14) (n:=24) (by decide +kernel) block2221_14Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_14Unit : (win reps2 14 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 14 1 = [[17, 258]] by decide +kernel]
  exact head2221_14

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_15_0_12 : part kit data 2 2 1 [17, 260] (win p22_15 0 12) 30574193503107228257193668136639598195024410721260 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_15_12_24 : part kit data 2 2 1 [17, 260] (win p22_15 12 12) 349428408421247922783716222706986658241216694175251 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_15Join_0_24 : part kit data 2 2 1 [17, 260] (win p22_15 0 24) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=12) (m:=12) block2221_15_0_12 block2221_15_12_24 (by decide +kernel)
theorem head2221_15 : [[17, 260]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_15) (n:=24) (by decide +kernel) block2221_15Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_15Unit : (win reps2 15 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 15 1 = [[17, 260]] by decide +kernel]
  exact head2221_15
theorem block2221_16_0_11 : part kit data 2 2 1 [20, 33] (win p22_16 0 11) 207207424651663242977801881995486183602899268845567 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_16_11_21 : part kit data 2 2 1 [20, 33] (win p22_16 11 10) 166938421752740651744917195274491830386678153953280 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_16Join_0_21 : part kit data 2 2 1 [20, 33] (win p22_16 0 21) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=11) (m:=10) block2221_16_0_11 block2221_16_11_21 (by decide +kernel)
theorem head2221_16 : [[20, 33]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_16) (n:=21) (by decide +kernel) block2221_16Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_16Unit : (win reps2 16 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 16 1 = [[20, 33]] by decide +kernel]
  exact head2221_16
theorem block2221_17_0_13 : part kit data 2 2 1 [20, 65] (win p22_17 0 13) 221326055841862417710250521925480180086893417662744 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_17_13_25 : part kit data 2 2 1 [20, 65] (win p22_17 13 12) 153001052587560663713669859697423617684476581836519 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_17Join_0_25 : part kit data 2 2 1 [20, 65] (win p22_17 0 25) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=13) (m:=12) block2221_17_0_13 block2221_17_13_25 (by decide +kernel)
theorem head2221_17 : [[20, 65]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_17) (n:=25) (by decide +kernel) block2221_17Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_17Unit : (win reps2 17 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 17 1 = [[20, 65]] by decide +kernel]
  exact head2221_17
theorem block2221_18_0_12 : part kit data 2 2 1 [20, 136] (win p22_18 0 12) 109264903260605001078277995504726056125183054282077 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_18_12_24 : part kit data 2 2 1 [20, 136] (win p22_18 12 12) 265222055353587635959760799136962217938279757023970 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_18_24_25 : part kit data 2 2 1 [20, 136] (win p22_18 24 1) 22835963423577826592089967402673690244458479616 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_18Join_12_25 : part kit data 2 2 1 [20, 136] (win p22_18 12 13) 265244891317011213786191956738697331775219392088802 = true :=
  splitPart (i:=12) (n:=12) (m:=1) block2221_18_12_24 block2221_18_24_25 (by decide +kernel)
theorem block2221_18Join_0_25 : part kit data 2 2 1 [20, 136] (win p22_18 0 25) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=12) (m:=13) block2221_18_0_12 block2221_18Join_12_25 (by decide +kernel)
theorem head2221_18 : [[20, 136]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_18) (n:=25) (by decide +kernel) block2221_18Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_18Unit : (win reps2 18 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 18 1 = [[20, 136]] by decide +kernel]
  exact head2221_18
theorem block2221_19_0_12 : part kit data 2 2 1 [20, 160] (win p22_19 0 12) 102190099875642503774268180138675172528079444611764 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_19_12_24 : part kit data 2 2 1 [20, 160] (win p22_19 12 12) 279266521948812187077507680214485615586674697334603 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_19Join_0_24 : part kit data 2 2 1 [20, 160] (win p22_19 0 24) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=12) (m:=12) block2221_19_0_12 block2221_19_12_24 (by decide +kernel)
theorem head2221_19 : [[20, 160]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_19) (n:=24) (by decide +kernel) block2221_19Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_19Unit : (win reps2 19 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 19 1 = [[20, 160]] by decide +kernel]
  exact head2221_19

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_20_0_12 : part kit data 2 2 1 [20, 192] (win p22_20 0 12) 158797257049073416020139875523901887530652195124706 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_20_12_25 : part kit data 2 2 1 [20, 192] (win p22_20 12 13) 273465758591125936439081298430470666091862187543071 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_20_25_26 : part kit data 2 2 1 [20, 192] (win p22_20 25 1) 368586717321878955205558670351887754885421072384 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_20Join_12_26 : part kit data 2 2 1 [20, 192] (win p22_20 12 14) 273831490813062403392444363554920488790582059043359 = true :=
  splitPart (i:=12) (n:=13) (m:=1) block2221_20_12_25 block2221_20_25_26 (by decide +kernel)
theorem block2221_20Join_0_26 : part kit data 2 2 1 [20, 192] (win p22_20 0 26) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=12) (m:=14) block2221_20_0_12 block2221_20Join_12_26 (by decide +kernel)
theorem head2221_20 : [[20, 192]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_20) (n:=26) (by decide +kernel) block2221_20Join_0_26) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_20Unit : (win reps2 20 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 20 1 = [[20, 192]] by decide +kernel]
  exact head2221_20
theorem block2221_21_0_12 : part kit data 2 2 1 [20, 257] (win p22_21 0 12) 232617584937490585629402152928454292723293393136497 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_21_12_24 : part kit data 2 2 1 [20, 257] (win p22_21 12 12) 172405427346547357923914249943600730481801909884046 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_21Join_0_24 : part kit data 2 2 1 [20, 257] (win p22_21 0 24) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=12) (m:=12) block2221_21_0_12 block2221_21_12_24 (by decide +kernel)
theorem head2221_21 : [[20, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_21) (n:=24) (by decide +kernel) block2221_21Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_21Unit : (win reps2 21 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 21 1 = [[20, 257]] by decide +kernel]
  exact head2221_21
theorem block2221_22_0_12 : part kit data 2 2 1 [20, 264] (win p22_22 0 12) 210426976324023906104568819569142220161082141154687 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_22_12_22 : part kit data 2 2 1 [20, 264] (win p22_22 12 10) 369790691564039072899348844005914760907651513868928 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_22Join_0_22 : part kit data 2 2 1 [20, 264] (win p22_22 0 22) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=12) (m:=10) block2221_22_0_12 block2221_22_12_22 (by decide +kernel)
theorem head2221_22 : [[20, 264]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_22) (n:=22) (by decide +kernel) block2221_22Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_22Unit : (win reps2 22 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 22 1 = [[20, 264]] by decide +kernel]
  exact head2221_22
theorem block2221_23_0_12 : part kit data 2 2 1 [48, 65] (win p22_23 0 12) 216688682350984851039502157958007775639429355257463 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_23_12_22 : part kit data 2 2 1 [48, 65] (win p22_23 12 10) 180846198162063355865459963234128856576188401992072 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_23Join_0_22 : part kit data 2 2 1 [48, 65] (win p22_23 0 22) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=12) (m:=10) block2221_23_0_12 block2221_23_12_22 (by decide +kernel)
theorem head2221_23 : [[48, 65]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_23) (n:=22) (by decide +kernel) block2221_23Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_23Unit : (win reps2 23 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 23 1 = [[48, 65]] by decide +kernel]
  exact head2221_23
theorem block2221_24_0_13 : part kit data 2 2 1 [48, 192] (win p22_24 0 13) 364484028412781636433541162942292211012874892453805 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_24_13_23 : part kit data 2 2 1 [48, 192] (win p22_24 13 10) 68485920872618445269601503854052565745264495713395 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_24Join_0_23 : part kit data 2 2 1 [48, 192] (win p22_24 0 23) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=13) (m:=10) block2221_24_0_13 block2221_24_13_23 (by decide +kernel)
theorem head2221_24 : [[48, 192]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_24) (n:=23) (by decide +kernel) block2221_24Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_24Unit : (win reps2 24 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 24 1 = [[48, 192]] by decide +kernel]
  exact head2221_24

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_25_0_12 : part kit data 2 2 1 [48, 257] (win p22_25 0 12) 43790077056806758398988639552788143266621181332155 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_25_12_23 : part kit data 2 2 1 [48, 257] (win p22_25 12 11) 342619127541155458466244268633858309401529163904324 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_25Join_0_23 : part kit data 2 2 1 [48, 257] (win p22_25 0 23) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=12) (m:=11) block2221_25_0_12 block2221_25_12_23 (by decide +kernel)
theorem head2221_25 : [[48, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_25) (n:=23) (by decide +kernel) block2221_25Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_25Unit : (win reps2 25 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 25 1 = [[48, 257]] by decide +kernel]
  exact head2221_25
theorem block2221_26_0_12 : part kit data 2 2 1 [65, 132] (win p22_26 0 12) 238978385767925242525540002312160287125131354967066 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_26_12_24 : part kit data 2 2 1 [65, 132] (win p22_26 12 12) 99838654632428835375379011848416023833033379410919 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_26_24_26 : part kit data 2 2 1 [65, 132] (win p22_26 24 2) 35761264930445318455621965972285641149019731263488 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_26Join_12_26 : part kit data 2 2 1 [65, 132] (win p22_26 12 14) 135188870789583474272603099551601943564523013141479 = true :=
  splitPart (i:=12) (n:=12) (m:=2) block2221_26_12_24 block2221_26_24_26 (by decide +kernel)
theorem block2221_26Join_0_26 : part kit data 2 2 1 [65, 132] (win p22_26 0 26) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=12) (m:=14) block2221_26_0_12 block2221_26Join_12_26 (by decide +kernel)
theorem head2221_26 : [[65, 132]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_26) (n:=26) (by decide +kernel) block2221_26Join_0_26) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_26Unit : (win reps2 26 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 26 1 = [[65, 132]] by decide +kernel]
  exact head2221_26
theorem block2221_27_0_12 : part kit data 2 2 1 [65, 160] (win p22_27 0 12) 21721943230421554359246939757650605126931330375663 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_27_12_23 : part kit data 2 2 1 [65, 160] (win p22_27 12 11) 369984761050657780181943369963512080792932115800080 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_27Join_0_23 : part kit data 2 2 1 [65, 160] (win p22_27 0 23) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=12) (m:=11) block2221_27_0_12 block2221_27_12_23 (by decide +kernel)
theorem head2221_27 : [[65, 160]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_27) (n:=23) (by decide +kernel) block2221_27Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_27Unit : (win reps2 27 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 27 1 = [[65, 160]] by decide +kernel]
  exact head2221_27
theorem block2221_28_0_11 : part kit data 2 2 1 [65, 258] (win p22_28 0 11) 31406956764421564365793181807282560513070542371132 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_28_11_23 : part kit data 2 2 1 [65, 258] (win p22_28 11 12) 179462110929222321980418666443535283939538399650512 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_28_23_25 : part kit data 2 2 1 [65, 258] (win p22_28 23 2) 187120736349722341996559965963157911524192309740547 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_28Join_11_25 : part kit data 2 2 1 [65, 258] (win p22_28 11 14) 366534320507578061664940536098235978871272208328403 = true :=
  splitPart (i:=11) (n:=12) (m:=2) block2221_28_11_23 block2221_28_23_25 (by decide +kernel)
theorem block2221_28Join_0_25 : part kit data 2 2 1 [65, 258] (win p22_28 0 25) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=11) (m:=14) block2221_28_0_11 block2221_28Join_11_25 (by decide +kernel)
theorem head2221_28 : [[65, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_28) (n:=25) (by decide +kernel) block2221_28Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_28Unit : (win reps2 28 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 28 1 = [[65, 258]] by decide +kernel]
  exact head2221_28
theorem block2221_29_0_11 : part kit data 2 2 1 [65, 260] (win p22_29 0 11) 169620428195760147376372495631613132456910741384132 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_29_11_24 : part kit data 2 2 1 [65, 260] (win p22_29 11 13) 210370221737430198653891584482949397146042891949115 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_29Join_0_24 : part kit data 2 2 1 [65, 260] (win p22_29 0 24) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=11) (m:=13) block2221_29_0_11 block2221_29_11_24 (by decide +kernel)
theorem head2221_29 : [[65, 260]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_29) (n:=24) (by decide +kernel) block2221_29Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_29Unit : (win reps2 29 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 29 1 = [[65, 260]] by decide +kernel]
  exact head2221_29

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_30_0_13 : part kit data 2 2 1 [80, 160] (win p22_30 0 13) 22995636052692402160058062810374153790164620393469 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_30_13_24 : part kit data 2 2 1 [80, 160] (win p22_30 13 11) 371620867220770607938369111914394172360006713919106 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_30Join_0_24 : part kit data 2 2 1 [80, 160] (win p22_30 0 24) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=13) (m:=11) block2221_30_0_13 block2221_30_13_24 (by decide +kernel)
theorem head2221_30 : [[80, 160]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_30) (n:=24) (by decide +kernel) block2221_30Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_30Unit : (win reps2 30 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 30 1 = [[80, 160]] by decide +kernel]
  exact head2221_30
theorem block2221_31_0_12 : part kit data 2 2 1 [80, 257] (win p22_31 0 12) 2911539964716653511317327973911013660458602305519 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_31_12_22 : part kit data 2 2 1 [80, 257] (win p22_31 12 10) 371260888929339656274805043031045739722512311150608 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_31Join_0_22 : part kit data 2 2 1 [80, 257] (win p22_31 0 22) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=12) (m:=10) block2221_31_0_12 block2221_31_12_22 (by decide +kernel)
theorem head2221_31 : [[80, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_31) (n:=22) (by decide +kernel) block2221_31Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_31Unit : (win reps2 31 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 31 1 = [[80, 257]] by decide +kernel]
  exact head2221_31
theorem block2221_32_0_11 : part kit data 2 2 1 [80, 260] (win p22_32 0 11) 66769390273124915410937341395312079812519882907702 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_32_11_23 : part kit data 2 2 1 [80, 260] (win p22_32 11 12) 324919872733818209965542542989919376410236860506057 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_32Join_0_23 : part kit data 2 2 1 [80, 260] (win p22_32 0 23) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=11) (m:=12) block2221_32_0_11 block2221_32_11_23 (by decide +kernel)
theorem head2221_32 : [[80, 260]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_32) (n:=23) (by decide +kernel) block2221_32Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_32Unit : (win reps2 32 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 32 1 = [[80, 260]] by decide +kernel]
  exact head2221_32
theorem block2221_33_0_11 : part kit data 2 2 1 [192, 257] (win p22_33 0 11) 166777316254930296939670488072868271502313142542731 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_33_11_23 : part kit data 2 2 1 [192, 257] (win p22_33 11 12) 230796801026707081172459473013949650733868253257333 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_33Join_0_23 : part kit data 2 2 1 [192, 257] (win p22_33 0 23) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=11) (m:=12) block2221_33_0_11 block2221_33_11_23 (by decide +kernel)
theorem head2221_33 : [[192, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_33) (n:=23) (by decide +kernel) block2221_33Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_33Unit : (win reps2 33 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 33 1 = [[192, 257]] by decide +kernel]
  exact head2221_33

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book2221Join_0_2 : (win reps2 0 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=1) (m:=1) head2221_0Unit head2221_1Unit
theorem book2221Join_2_4 : (win reps2 2 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=2) (n:=1) (m:=1) head2221_2Unit head2221_3Unit
theorem book2221Join_0_4 : (win reps2 0 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=2) (m:=2) book2221Join_0_2 book2221Join_2_4
theorem book2221Join_4_6 : (win reps2 4 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=4) (n:=1) (m:=1) head2221_4Unit head2221_5Unit
theorem book2221Join_6_8 : (win reps2 6 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=6) (n:=1) (m:=1) head2221_6Unit head2221_7Unit
theorem book2221Join_4_8 : (win reps2 4 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=4) (n:=2) (m:=2) book2221Join_4_6 book2221Join_6_8
theorem book2221Join_0_8 : (win reps2 0 8).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=4) (m:=4) book2221Join_0_4 book2221Join_4_8
theorem book2221Join_8_10 : (win reps2 8 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=8) (n:=1) (m:=1) head2221_8Unit head2221_9Unit
theorem book2221Join_10_12 : (win reps2 10 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=10) (n:=1) (m:=1) head2221_10Unit head2221_11Unit
theorem book2221Join_8_12 : (win reps2 8 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=8) (n:=2) (m:=2) book2221Join_8_10 book2221Join_10_12
theorem book2221Join_12_14 : (win reps2 12 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=12) (n:=1) (m:=1) head2221_12Unit head2221_13Unit
theorem book2221Join_15_17 : (win reps2 15 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=15) (n:=1) (m:=1) head2221_15Unit head2221_16Unit
theorem book2221Join_14_17 : (win reps2 14 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=14) (n:=1) (m:=2) head2221_14Unit book2221Join_15_17
theorem book2221Join_12_17 : (win reps2 12 5).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=12) (n:=2) (m:=3) book2221Join_12_14 book2221Join_14_17
theorem book2221Join_8_17 : (win reps2 8 9).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=8) (n:=4) (m:=5) book2221Join_8_12 book2221Join_12_17
theorem book2221Join_0_17 : (win reps2 0 17).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=8) (m:=9) book2221Join_0_8 book2221Join_8_17
theorem book2221Join_17_19 : (win reps2 17 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=17) (n:=1) (m:=1) head2221_17Unit head2221_18Unit
theorem book2221Join_19_21 : (win reps2 19 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=19) (n:=1) (m:=1) head2221_19Unit head2221_20Unit
theorem book2221Join_17_21 : (win reps2 17 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=17) (n:=2) (m:=2) book2221Join_17_19 book2221Join_19_21
theorem book2221Join_21_23 : (win reps2 21 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=21) (n:=1) (m:=1) head2221_21Unit head2221_22Unit
theorem book2221Join_23_25 : (win reps2 23 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=23) (n:=1) (m:=1) head2221_23Unit head2221_24Unit
theorem book2221Join_21_25 : (win reps2 21 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=21) (n:=2) (m:=2) book2221Join_21_23 book2221Join_23_25
theorem book2221Join_17_25 : (win reps2 17 8).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=17) (n:=4) (m:=4) book2221Join_17_21 book2221Join_21_25
theorem book2221Join_25_27 : (win reps2 25 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=25) (n:=1) (m:=1) head2221_25Unit head2221_26Unit
theorem book2221Join_27_29 : (win reps2 27 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=27) (n:=1) (m:=1) head2221_27Unit head2221_28Unit
theorem book2221Join_25_29 : (win reps2 25 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=25) (n:=2) (m:=2) book2221Join_25_27 book2221Join_27_29
theorem book2221Join_29_31 : (win reps2 29 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=29) (n:=1) (m:=1) head2221_29Unit head2221_30Unit
theorem book2221Join_32_34 : (win reps2 32 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=32) (n:=1) (m:=1) head2221_32Unit head2221_33Unit
theorem book2221Join_31_34 : (win reps2 31 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=31) (n:=1) (m:=2) head2221_31Unit book2221Join_32_34
theorem book2221Join_29_34 : (win reps2 29 5).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=29) (n:=2) (m:=3) book2221Join_29_31 book2221Join_31_34
theorem book2221Join_25_34 : (win reps2 25 9).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=25) (n:=4) (m:=5) book2221Join_25_29 book2221Join_29_34
theorem book2221Join_17_34 : (win reps2 17 17).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=17) (n:=8) (m:=9) book2221Join_17_25 book2221Join_25_34
theorem book2221Join_0_34 : (win reps2 0 34).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=17) (m:=17) book2221Join_0_17 book2221Join_17_34
theorem book2221 : (kit.heads 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  endAll (xs:=reps2) (n:=34) (by decide +kernel) book2221Join_0_34

end EFL13M33Three.QuadNine.OddFour.Tables.Y3

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem allBook : Book kit data bundle :=
  dispatch kit data bundle book4300 book4210 book4111 book3310 book3220 book3211 book2221
theorem allPending : kit.Pending bundle := pending kit data bundle allFacts allBook

end EFL13M33Three.QuadNine.OddFour.Tables.Y3
namespace EFL13M33Three.QuadNine.OddFour.Tables.Y3
open OddThree.OrbitRows
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem cellInput : OddFour.CellsOK kit := OddFour.Cells.Y3.asCells (K:=kit) (by decide +kernel)
theorem assembled : ∃ K : Slim.Kit roots, OddFour.CellsOK K ∧ K.Checked := by
  refine ⟨kit,cellInput,?_⟩
  intro a b c d hs q hq
  exact ⟨kit.lookup bundle a b q, allPending a b c d hs q hq⟩
end EFL13M33Three.QuadNine.OddFour.Tables.Y3
