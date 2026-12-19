module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY7G2
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY7G11
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY7G22
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY7G24
@[expose] public section
set_option Elab.async false

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_45_0_18 : part kit data 2 1 1 [20, 96, 384] (win p32_45 0 18) 887680106305930652251206626034152881978070794239 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_45_18_33 : part kit data 2 1 1 [20, 96, 384] (win p32_45 18 15) 582042192289673125824008352070218921109362594303 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_45Join_0_33 : part kit data 2 1 1 [20, 96, 384] (win p32_45 0 33) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=15) block3211_45_0_18 block3211_45_18_33 (by decide +kernel)
theorem head3211_45 : [[20, 96, 384]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_45) (n:=33) (by decide +kernel) block3211_45Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_45Unit : (win reps3 45 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 45 1 = [[20, 96, 384]] by decide +kernel]
  exact head3211_45
theorem block3211_46_0_17 : part kit data 2 1 1 [33, 66, 136] (win p32_46 0 17) 1419987365821386125539847987082580446856288925695 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_46_17_34 : part kit data 2 1 1 [33, 66, 136] (win p32_46 17 17) 1280277407963136901745050609259359749407647883263 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_46_34_37 : part kit data 2 1 1 [33, 66, 136] (win p32_46 34 3) 1137606455245474810896048686476458902894656394213 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_46Join_17_37 : part kit data 2 1 1 [33, 66, 136] (win p32_46 17 20) 1320329557228733643644930190333253082269626589183 = true :=
  splitPart (i:=17) (n:=17) (m:=3) block3211_46_17_34 block3211_46_34_37 (by decide +kernel)
theorem block3211_46Join_0_37 : part kit data 2 1 1 [33, 66, 136] (win p32_46 0 37) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=17) (m:=20) block3211_46_0_17 block3211_46Join_17_37 (by decide +kernel)
theorem head3211_46 : [[33, 66, 136]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_46) (n:=37) (by decide +kernel) block3211_46Join_0_37) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_46Unit : (win reps3 46 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 46 1 = [[33, 66, 136]] by decide +kernel]
  exact head3211_46
theorem block3211_47_0_18 : part kit data 2 1 1 [33, 66, 384] (win p32_47 0 18) 1198057292960677504280166620408361696590196277247 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_47_18_32 : part kit data 2 1 1 [33, 66, 384] (win p32_47 18 14) 999952852642461428707539355453694568727467242495 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_47Join_0_32 : part kit data 2 1 1 [33, 66, 384] (win p32_47 0 32) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=14) block3211_47_0_18 block3211_47_18_32 (by decide +kernel)
theorem head3211_47 : [[33, 66, 384]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_47) (n:=32) (by decide +kernel) block3211_47Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_47Unit : (win reps3 47 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 47 1 = [[33, 66, 384]] by decide +kernel]
  exact head3211_47
theorem block3211_48_0_16 : part kit data 2 1 1 [33, 72, 130] (win p32_48 0 16) 702473266174795960768301381850022809941372270591 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_48_16_32 : part kit data 2 1 1 [33, 72, 130] (win p32_48 16 16) 850639493733797964830862563559045605620669331895 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_48Join_0_32 : part kit data 2 1 1 [33, 72, 130] (win p32_48 0 32) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=16) (m:=16) block3211_48_0_16 block3211_48_16_32 (by decide +kernel)
theorem head3211_48 : [[33, 72, 130]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_48) (n:=32) (by decide +kernel) block3211_48Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_48Unit : (win reps3 48 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 48 1 = [[33, 72, 130]] by decide +kernel]
  exact head3211_48
theorem block3211_49_0_17 : part kit data 2 1 1 [33, 72, 258] (win p32_49 0 17) 544761363581937677747623195604412883656331231231 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_49_17_33 : part kit data 2 1 1 [33, 72, 258] (win p32_49 17 16) 678075673793451732234289500586895720227651517439 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_49_33_36 : part kit data 2 1 1 [33, 72, 258] (win p32_49 33 3) 1290628449678026303282097890019157911325533032817 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_49Join_17_36 : part kit data 2 1 1 [33, 72, 258] (win p32_49 17 19) 1409184001281031749386263479406599097688599624703 = true :=
  splitPart (i:=17) (n:=16) (m:=3) block3211_49_17_33 block3211_49_33_36 (by decide +kernel)
theorem block3211_49Join_0_36 : part kit data 2 1 1 [33, 72, 258] (win p32_49 0 36) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=17) (m:=19) block3211_49_0_17 block3211_49Join_17_36 (by decide +kernel)
theorem head3211_49 : [[33, 72, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_49) (n:=36) (by decide +kernel) block3211_49Join_0_36) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_49Unit : (win reps3 49 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 49 1 = [[33, 72, 258]] by decide +kernel]
  exact head3211_49

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_50_0_17 : part kit data 2 1 1 [33, 72, 260] (win p32_50 0 17) 1277743315632922854534428847583255938164638613503 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_50_17_30 : part kit data 2 1 1 [33, 72, 260] (win p32_50 17 13) 1455747877968442202624344381009569560489807374015 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_50Join_0_30 : part kit data 2 1 1 [33, 72, 260] (win p32_50 0 30) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=17) (m:=13) block3211_50_0_17 block3211_50_17_30 (by decide +kernel)
theorem head3211_50 : [[33, 72, 260]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_50) (n:=30) (by decide +kernel) block3211_50Join_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_50Unit : (win reps3 50 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 50 1 = [[33, 72, 260]] by decide +kernel]
  exact head3211_50
theorem block3211_51_0_17 : part kit data 2 1 1 [33, 72, 384] (win p32_51 0 17) 453839923747536281392378623245876839790453716863 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_51_17_34 : part kit data 2 1 1 [33, 72, 384] (win p32_51 17 17) 919949317325696865995564599275170078424544608255 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_51_34_37 : part kit data 2 1 1 [33, 72, 384] (win p32_51 34 3) 825017201080038274800262121132325846435299328436 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_51Join_17_37 : part kit data 2 1 1 [33, 72, 384] (win p32_51 17 20) 1014148449054863603987631292873932280219765080063 = true :=
  splitPart (i:=17) (n:=17) (m:=3) block3211_51_17_34 block3211_51_34_37 (by decide +kernel)
theorem block3211_51Join_0_37 : part kit data 2 1 1 [33, 72, 384] (win p32_51 0 37) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=17) (m:=20) block3211_51_0_17 block3211_51Join_17_37 (by decide +kernel)
theorem head3211_51 : [[33, 72, 384]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_51) (n:=37) (by decide +kernel) block3211_51Join_0_37) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_51Unit : (win reps3 51 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 51 1 = [[33, 72, 384]] by decide +kernel]
  exact head3211_51
theorem block3211_52_0_17 : part kit data 2 1 1 [33, 136, 260] (win p32_52 0 17) 1421778406813906626429566228589159472987621029879 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_52_17_31 : part kit data 2 1 1 [33, 136, 260] (win p32_52 17 14) 1415769777547091434228101192315588868579016457199 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_52Join_0_31 : part kit data 2 1 1 [33, 136, 260] (win p32_52 0 31) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=17) (m:=14) block3211_52_0_17 block3211_52_17_31 (by decide +kernel)
theorem head3211_52 : [[33, 136, 260]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_52) (n:=31) (by decide +kernel) block3211_52Join_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_52Unit : (win reps3 52 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 52 1 = [[33, 136, 260]] by decide +kernel]
  exact head3211_52
theorem block3211_53_0_18 : part kit data 2 1 1 [36, 72, 384] (win p32_53 0 18) 1073088991892493270451003406349473069957184880639 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_53_18_27 : part kit data 2 1 1 [36, 72, 384] (win p32_53 18 9) 1119229687048135608672473971465946042345500660221 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_53Join_0_27 : part kit data 2 1 1 [36, 72, 384] (win p32_53 0 27) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=9) block3211_53_0_18 block3211_53_18_27 (by decide +kernel)
theorem head3211_53 : [[36, 72, 384]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_53) (n:=27) (by decide +kernel) block3211_53Join_0_27) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_53Unit : (win reps3 53 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 53 1 = [[36, 72, 384]] by decide +kernel]
  exact head3211_53

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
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
theorem book3211Join_14_16 : (win reps3 14 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=14) (n:=1) (m:=1) head3211_14Unit head3211_15Unit
theorem book3211Join_13_16 : (win reps3 13 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=13) (n:=1) (m:=2) head3211_13Unit book3211Join_14_16
theorem book3211Join_16_18 : (win reps3 16 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=16) (n:=1) (m:=1) head3211_16Unit head3211_17Unit
theorem book3211Join_18_20 : (win reps3 18 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=18) (n:=1) (m:=1) head3211_18Unit head3211_19Unit
theorem book3211Join_16_20 : (win reps3 16 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=16) (n:=2) (m:=2) book3211Join_16_18 book3211Join_18_20
theorem book3211Join_13_20 : (win reps3 13 7).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=13) (n:=3) (m:=4) book3211Join_13_16 book3211Join_16_20
theorem book3211Join_21_23 : (win reps3 21 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=21) (n:=1) (m:=1) head3211_21Unit head3211_22Unit
theorem book3211Join_20_23 : (win reps3 20 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=20) (n:=1) (m:=2) head3211_20Unit book3211Join_21_23
theorem book3211Join_23_25 : (win reps3 23 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=23) (n:=1) (m:=1) head3211_23Unit head3211_24Unit
theorem book3211Join_25_27 : (win reps3 25 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=25) (n:=1) (m:=1) head3211_25Unit head3211_26Unit
theorem book3211Join_23_27 : (win reps3 23 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=23) (n:=2) (m:=2) book3211Join_23_25 book3211Join_25_27
theorem book3211Join_20_27 : (win reps3 20 7).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=20) (n:=3) (m:=4) book3211Join_20_23 book3211Join_23_27
theorem book3211Join_13_27 : (win reps3 13 14).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=13) (n:=7) (m:=7) book3211Join_13_20 book3211Join_20_27
theorem book3211Join_0_27 : (win reps3 0 27).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=13) (m:=14) book3211Join_0_13 book3211Join_13_27
theorem book3211Join_28_30 : (win reps3 28 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=28) (n:=1) (m:=1) head3211_28Unit head3211_29Unit
theorem book3211Join_27_30 : (win reps3 27 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=27) (n:=1) (m:=2) head3211_27Unit book3211Join_28_30
theorem book3211Join_31_33 : (win reps3 31 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=31) (n:=1) (m:=1) head3211_31Unit head3211_32Unit
theorem book3211Join_30_33 : (win reps3 30 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=30) (n:=1) (m:=2) head3211_30Unit book3211Join_31_33
theorem book3211Join_27_33 : (win reps3 27 6).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=27) (n:=3) (m:=3) book3211Join_27_30 book3211Join_30_33
theorem book3211Join_34_36 : (win reps3 34 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=34) (n:=1) (m:=1) head3211_34Unit head3211_35Unit
theorem book3211Join_33_36 : (win reps3 33 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=33) (n:=1) (m:=2) head3211_33Unit book3211Join_34_36
theorem book3211Join_36_38 : (win reps3 36 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=36) (n:=1) (m:=1) head3211_36Unit head3211_37Unit
theorem book3211Join_38_40 : (win reps3 38 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=38) (n:=1) (m:=1) head3211_38Unit head3211_39Unit
theorem book3211Join_36_40 : (win reps3 36 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=36) (n:=2) (m:=2) book3211Join_36_38 book3211Join_38_40
theorem book3211Join_33_40 : (win reps3 33 7).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=33) (n:=3) (m:=4) book3211Join_33_36 book3211Join_36_40
theorem book3211Join_27_40 : (win reps3 27 13).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=27) (n:=6) (m:=7) book3211Join_27_33 book3211Join_33_40
theorem book3211Join_41_43 : (win reps3 41 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=41) (n:=1) (m:=1) head3211_41Unit head3211_42Unit
theorem book3211Join_40_43 : (win reps3 40 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=40) (n:=1) (m:=2) head3211_40Unit book3211Join_41_43
theorem book3211Join_43_45 : (win reps3 43 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=43) (n:=1) (m:=1) head3211_43Unit head3211_44Unit
theorem book3211Join_45_47 : (win reps3 45 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=45) (n:=1) (m:=1) head3211_45Unit head3211_46Unit
theorem book3211Join_43_47 : (win reps3 43 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=43) (n:=2) (m:=2) book3211Join_43_45 book3211Join_45_47
theorem book3211Join_40_47 : (win reps3 40 7).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=40) (n:=3) (m:=4) book3211Join_40_43 book3211Join_43_47
theorem book3211Join_48_50 : (win reps3 48 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=48) (n:=1) (m:=1) head3211_48Unit head3211_49Unit
theorem book3211Join_47_50 : (win reps3 47 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=47) (n:=1) (m:=2) head3211_47Unit book3211Join_48_50
theorem book3211Join_50_52 : (win reps3 50 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=50) (n:=1) (m:=1) head3211_50Unit head3211_51Unit
theorem book3211Join_52_54 : (win reps3 52 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=52) (n:=1) (m:=1) head3211_52Unit head3211_53Unit
theorem book3211Join_50_54 : (win reps3 50 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=50) (n:=2) (m:=2) book3211Join_50_52 book3211Join_52_54
theorem book3211Join_47_54 : (win reps3 47 7).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=47) (n:=3) (m:=4) book3211Join_47_50 book3211Join_50_54
theorem book3211Join_40_54 : (win reps3 40 14).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=40) (n:=7) (m:=7) book3211Join_40_47 book3211Join_47_54
theorem book3211Join_27_54 : (win reps3 27 27).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=27) (n:=13) (m:=14) book3211Join_27_40 book3211Join_40_54
theorem book3211Join_0_54 : (win reps3 0 54).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=27) (m:=27) book3211Join_0_27 book3211Join_27_54
theorem book3211 : (kit.heads 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  endAll (xs:=reps3) (n:=54) (by decide +kernel) book3211Join_0_54

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_0_0_11 : part kit data 2 2 1 [3, 12] (win p22_0 0 11) 1011782445577389457178416350417114845583060221943 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_0_11_20 : part kit data 2 2 1 [3, 12] (win p22_0 11 9) 455428185246596238531539905785356146087632060863 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_0Join_0_20 : part kit data 2 2 1 [3, 12] (win p22_0 0 20) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=9) block2221_0_0_11 block2221_0_11_20 (by decide +kernel)
theorem head2221_0 : [[3, 12]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_0) (n:=20) (by decide +kernel) block2221_0Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_0Unit : (win reps2 0 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 0 1 = [[3, 12]] by decide +kernel]
  exact head2221_0
theorem block2221_1_0_14 : part kit data 2 2 1 [3, 20] (win p22_1 0 14) 1459717555256373845188961622723019197268318385151 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_1_14_18 : part kit data 2 2 1 [3, 20] (win p22_1 14 4) 22814381813353056862035085311223065768809570270 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_1Join_0_18 : part kit data 2 2 1 [3, 20] (win p22_1 0 18) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=14) (m:=4) block2221_1_0_14 block2221_1_14_18 (by decide +kernel)
theorem head2221_1 : [[3, 20]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_1) (n:=18) (by decide +kernel) block2221_1Join_0_18) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_1Unit : (win reps2 1 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 1 1 = [[3, 20]] by decide +kernel]
  exact head2221_1
theorem block2221_2_0_13 : part kit data 2 2 1 [3, 36] (win p22_2 0 13) 725375143995608049336208416239679428826798259198 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_2_13_19 : part kit data 2 2 1 [3, 36] (win p22_2 13 6) 741835506320187358542940697999418370059049616895 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_2Join_0_19 : part kit data 2 2 1 [3, 36] (win p22_2 0 19) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=13) (m:=6) block2221_2_0_13 block2221_2_13_19 (by decide +kernel)
theorem head2221_2 : [[3, 36]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_2) (n:=19) (by decide +kernel) block2221_2Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_2Unit : (win reps2 2 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 2 1 = [[3, 36]] by decide +kernel]
  exact head2221_2
theorem block2221_3_0_13 : part kit data 2 2 1 [3, 96] (win p22_3 0 13) 730688581348822690604773630149788838597661022207 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_3_13_21 : part kit data 2 2 1 [3, 96] (win p22_3 13 8) 738662918462270343983902737485083151196109683198 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_3Join_0_21 : part kit data 2 2 1 [3, 96] (win p22_3 0 21) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=13) (m:=8) block2221_3_0_13 block2221_3_13_21 (by decide +kernel)
theorem head2221_3 : [[3, 96]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_3) (n:=21) (by decide +kernel) block2221_3Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_3Unit : (win reps2 3 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 3 1 = [[3, 96]] by decide +kernel]
  exact head2221_3
theorem block2221_4_0_11 : part kit data 2 2 1 [5, 10] (win p22_4 0 11) 332654587087614082119639997098354078615620024319 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_4_11_20 : part kit data 2 2 1 [5, 10] (win p22_4 11 9) 1174518998198585021443529013713997421332253506555 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_4Join_0_20 : part kit data 2 2 1 [5, 10] (win p22_4 0 20) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=9) block2221_4_0_11 block2221_4_11_20 (by decide +kernel)
theorem head2221_4 : [[5, 10]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_4) (n:=20) (by decide +kernel) block2221_4Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_4Unit : (win reps2 4 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 4 1 = [[5, 10]] by decide +kernel]
  exact head2221_4
theorem block2221_5_0_13 : part kit data 2 2 1 [5, 18] (win p22_5 0 13) 698668713942447507198356137962232210390341091327 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_5_13_23 : part kit data 2 2 1 [5, 18] (win p22_5 13 10) 762855333131020700360614962146115799434740364542 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_5Join_0_23 : part kit data 2 2 1 [5, 18] (win p22_5 0 23) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=13) (m:=10) block2221_5_0_13 block2221_5_13_23 (by decide +kernel)
theorem head2221_5 : [[5, 18]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_5) (n:=23) (by decide +kernel) block2221_5Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_5Unit : (win reps2 5 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 5 1 = [[5, 18]] by decide +kernel]
  exact head2221_5
theorem block2221_6_0_12 : part kit data 2 2 1 [5, 24] (win p22_6 0 12) 194117817911584047348793996248625890304028704607 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6_12_23 : part kit data 2 2 1 [5, 24] (win p22_6 12 11) 1450071524085702607299453696065988519584498440958 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6Join_0_23 : part kit data 2 2 1 [5, 24] (win p22_6 0 23) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=12) (m:=11) block2221_6_0_12 block2221_6_12_23 (by decide +kernel)
theorem head2221_6 : [[5, 24]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_6) (n:=23) (by decide +kernel) block2221_6Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_6Unit : (win reps2 6 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 6 1 = [[5, 24]] by decide +kernel]
  exact head2221_6
theorem block2221_7_0_12 : part kit data 2 2 1 [5, 34] (win p22_7 0 12) 1360299448892322383031819793363815333214980914926 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_7_12_21 : part kit data 2 2 1 [5, 34] (win p22_7 12 9) 101208547636907504624740937358906829100455687135 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_7Join_0_21 : part kit data 2 2 1 [5, 34] (win p22_7 0 21) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=12) (m:=9) block2221_7_0_12 block2221_7_12_21 (by decide +kernel)
theorem head2221_7 : [[5, 34]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_7) (n:=21) (by decide +kernel) block2221_7Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_7Unit : (win reps2 7 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 7 1 = [[5, 34]] by decide +kernel]
  exact head2221_7

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_8_0_12 : part kit data 2 2 1 [5, 66] (win p22_8 0 12) 315150817430661381120312533740981180908969066238 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_8_12_22 : part kit data 2 2 1 [5, 66] (win p22_8 12 10) 1174963372985287971201368791505851262197686989823 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_8Join_0_22 : part kit data 2 2 1 [5, 66] (win p22_8 0 22) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=12) (m:=10) block2221_8_0_12 block2221_8_12_22 (by decide +kernel)
theorem head2221_8 : [[5, 66]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_8) (n:=22) (by decide +kernel) block2221_8Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_8Unit : (win reps2 8 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 8 1 = [[5, 66]] by decide +kernel]
  exact head2221_8
theorem block2221_9_0_12 : part kit data 2 2 1 [5, 72] (win p22_9 0 12) 904193789153029061737994210559190014706165579518 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_9_12_19 : part kit data 2 2 1 [5, 72] (win p22_9 12 7) 1288089417575968835244884424559308126112807908343 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_9Join_0_19 : part kit data 2 2 1 [5, 72] (win p22_9 0 19) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=12) (m:=7) block2221_9_0_12 block2221_9_12_19 (by decide +kernel)
theorem head2221_9 : [[5, 72]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_9) (n:=19) (by decide +kernel) block2221_9Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_9Unit : (win reps2 9 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 9 1 = [[5, 72]] by decide +kernel]
  exact head2221_9
theorem block2221_10_0_10 : part kit data 2 2 1 [5, 96] (win p22_10 0 10) 342104093667869858601191079478046328661811001087 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_10_10_19 : part kit data 2 2 1 [5, 96] (win p22_10 10 9) 1120824813474757504912312017887685437996394278910 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_10Join_0_19 : part kit data 2 2 1 [5, 96] (win p22_10 0 19) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=10) (m:=9) block2221_10_0_10 block2221_10_10_19 (by decide +kernel)
theorem head2221_10 : [[5, 96]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_10) (n:=19) (by decide +kernel) block2221_10Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_10Unit : (win reps2 10 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 10 1 = [[5, 96]] by decide +kernel]
  exact head2221_10
theorem block2221_11_0_14 : part kit data 2 2 1 [12, 17] (win p22_11 0 14) 720134865623251069886703398539925868899739138815 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_11_14_21 : part kit data 2 2 1 [12, 17] (win p22_11 14 7) 742147668112520126934140857513175178979650029022 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_11Join_0_21 : part kit data 2 2 1 [12, 17] (win p22_11 0 21) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=14) (m:=7) block2221_11_0_14 block2221_11_14_21 (by decide +kernel)
theorem head2221_11 : [[12, 17]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_11) (n:=21) (by decide +kernel) block2221_11Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_11Unit : (win reps2 11 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 11 1 = [[12, 17]] by decide +kernel]
  exact head2221_11
theorem block2221_12_0_13 : part kit data 2 2 1 [12, 33] (win p22_12 0 13) 1445679236152142219165178671015976185537767112143 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_12_13_21 : part kit data 2 2 1 [12, 33] (win p22_12 13 8) 752282646261718232116223634071271426251524993022 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_12Join_0_21 : part kit data 2 2 1 [12, 33] (win p22_12 0 21) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=13) (m:=8) block2221_12_0_13 block2221_12_13_21 (by decide +kernel)
theorem head2221_12 : [[12, 33]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_12) (n:=21) (by decide +kernel) block2221_12Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_12Unit : (win reps2 12 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 12 1 = [[12, 33]] by decide +kernel]
  exact head2221_12
theorem block2221_13_0_12 : part kit data 2 2 1 [12, 96] (win p22_13 0 12) 913027311391539588963178778430432684777106372543 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_13_12_21 : part kit data 2 2 1 [12, 96] (win p22_13 12 9) 556592145810913468962770116801198476824429951231 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_13Join_0_21 : part kit data 2 2 1 [12, 96] (win p22_13 0 21) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=12) (m:=9) block2221_13_0_12 block2221_13_12_21 (by decide +kernel)
theorem head2221_13 : [[12, 96]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_13) (n:=21) (by decide +kernel) block2221_13Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_13Unit : (win reps2 13 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 13 1 = [[12, 96]] by decide +kernel]
  exact head2221_13
theorem block2221_14_0_12 : part kit data 2 2 1 [17, 34] (win p22_14 0 12) 535237974270011396917344315579632044353397265407 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_14_12_19 : part kit data 2 2 1 [17, 34] (win p22_14 12 7) 931972653865776828202562131448025235347148045534 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_14Join_0_19 : part kit data 2 2 1 [17, 34] (win p22_14 0 19) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=12) (m:=7) block2221_14_0_12 block2221_14_12_19 (by decide +kernel)
theorem head2221_14 : [[17, 34]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_14) (n:=19) (by decide +kernel) block2221_14Join_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_14Unit : (win reps2 14 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 14 1 = [[17, 34]] by decide +kernel]
  exact head2221_14
theorem block2221_15_0_13 : part kit data 2 2 1 [17, 36] (win p22_15 0 13) 982926823903265854922404991945487539639695171294 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_15_13_21 : part kit data 2 2 1 [17, 36] (win p22_15 13 8) 1209537489650997944930353672370481743268988596735 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_15Join_0_21 : part kit data 2 2 1 [17, 36] (win p22_15 0 21) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=13) (m:=8) block2221_15_0_13 block2221_15_13_21 (by decide +kernel)
theorem head2221_15 : [[17, 36]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_15) (n:=21) (by decide +kernel) block2221_15Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_15Unit : (win reps2 15 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 15 1 = [[17, 36]] by decide +kernel]
  exact head2221_15

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_16_0_13 : part kit data 2 2 1 [17, 96] (win p22_16 0 13) 1410047539510231338315558994002954738495192979455 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_16_13_22 : part kit data 2 2 1 [17, 96] (win p22_16 13 9) 787824726054390412744818791232915074199456837631 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_16Join_0_22 : part kit data 2 2 1 [17, 96] (win p22_16 0 22) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=13) (m:=9) block2221_16_0_13 block2221_16_13_22 (by decide +kernel)
theorem head2221_16 : [[17, 96]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_16) (n:=22) (by decide +kernel) block2221_16Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_16Unit : (win reps2 16 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 16 1 = [[17, 96]] by decide +kernel]
  exact head2221_16
theorem block2221_17_0_12 : part kit data 2 2 1 [20, 33] (win p22_17 0 12) 154900820888014856498766317200160031695558791103 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_17_12_22 : part kit data 2 2 1 [20, 33] (win p22_17 12 10) 1358706856048409785657666087211926985827264639486 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_17Join_0_22 : part kit data 2 2 1 [20, 33] (win p22_17 0 22) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=12) (m:=10) block2221_17_0_12 block2221_17_12_22 (by decide +kernel)
theorem head2221_17 : [[20, 33]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_17) (n:=22) (by decide +kernel) block2221_17Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_17Unit : (win reps2 17 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 17 1 = [[20, 33]] by decide +kernel]
  exact head2221_17
theorem block2221_18_0_13 : part kit data 2 2 1 [20, 65] (win p22_18 0 13) 877254856432446688174354896141497824278086027263 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_18_13_21 : part kit data 2 2 1 [20, 65] (win p22_18 13 8) 1415819298561968823299657308776269476470364961278 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_18Join_0_21 : part kit data 2 2 1 [20, 65] (win p22_18 0 21) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=13) (m:=8) block2221_18_0_13 block2221_18_13_21 (by decide +kernel)
theorem head2221_18 : [[20, 65]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_18) (n:=21) (by decide +kernel) block2221_18Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_18Unit : (win reps2 18 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 18 1 = [[20, 65]] by decide +kernel]
  exact head2221_18
theorem block2221_19_0_12 : part kit data 2 2 1 [20, 72] (win p22_19 0 12) 631779768117385298897918086964995143382510554014 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_19_12_23 : part kit data 2 2 1 [20, 72] (win p22_19 12 11) 841361464410617244996732170677673415715002643967 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_19Join_0_23 : part kit data 2 2 1 [20, 72] (win p22_19 0 23) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=12) (m:=11) block2221_19_0_12 block2221_19_12_23 (by decide +kernel)
theorem head2221_19 : [[20, 72]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_19) (n:=23) (by decide +kernel) block2221_19Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_19Unit : (win reps2 19 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 19 1 = [[20, 72]] by decide +kernel]
  exact head2221_19
theorem block2221_20_0_14 : part kit data 2 2 1 [20, 96] (win p22_20 0 14) 1072781528482181432926228241730707804002643527679 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_20_14_22 : part kit data 2 2 1 [20, 96] (win p22_20 14 8) 1173171122037315782962449904837278840615076886782 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_20Join_0_22 : part kit data 2 2 1 [20, 96] (win p22_20 0 22) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=14) (m:=8) block2221_20_0_14 block2221_20_14_22 (by decide +kernel)
theorem head2221_20 : [[20, 96]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_20) (n:=22) (by decide +kernel) block2221_20Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_20Unit : (win reps2 20 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 20 1 = [[20, 96]] by decide +kernel]
  exact head2221_20
theorem block2221_21_0_10 : part kit data 2 2 1 [33, 66] (win p22_21 0 10) 1454830210100567870086530574506536957314518253751 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_21_10_20 : part kit data 2 2 1 [33, 66] (win p22_21 10 10) 831621050953881163409155091527576160776544550910 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_21Join_0_20 : part kit data 2 2 1 [33, 66] (win p22_21 0 20) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=10) (m:=10) block2221_21_0_10 block2221_21_10_20 (by decide +kernel)
theorem head2221_21 : [[33, 66]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_21) (n:=20) (by decide +kernel) block2221_21Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_21Unit : (win reps2 21 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 21 1 = [[33, 66]] by decide +kernel]
  exact head2221_21
theorem block2221_22_0_12 : part kit data 2 2 1 [33, 72] (win p22_22 0 12) 720163520634030110853004697883815263320608309215 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_22_12_22 : part kit data 2 2 1 [33, 72] (win p22_22 12 10) 741453823592037951133925386026630498253330744822 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_22Join_0_22 : part kit data 2 2 1 [33, 72] (win p22_22 0 22) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=12) (m:=10) block2221_22_0_12 block2221_22_12_22 (by decide +kernel)
theorem head2221_22 : [[33, 72]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_22) (n:=22) (by decide +kernel) block2221_22Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_22Unit : (win reps2 22 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 22 1 = [[33, 72]] by decide +kernel]
  exact head2221_22
theorem block2221_23_0_12 : part kit data 2 2 1 [33, 130] (win p22_23 0 12) 1167806397114143067593120007222727720053740928911 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_23_12_22 : part kit data 2 2 1 [33, 130] (win p22_23 12 10) 316712405022905480154025812160311144295963820414 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_23Join_0_22 : part kit data 2 2 1 [33, 130] (win p22_23 0 22) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=12) (m:=10) block2221_23_0_12 block2221_23_12_22 (by decide +kernel)
theorem head2221_23 : [[33, 130]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_23) (n:=22) (by decide +kernel) block2221_23Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_23Unit : (win reps2 23 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 23 1 = [[33, 130]] by decide +kernel]
  exact head2221_23

end EFL13M33Three.QuadNine.OddFour.Tables.Y7
