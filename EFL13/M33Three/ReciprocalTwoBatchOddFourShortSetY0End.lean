module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY0G2
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY0G9
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY0G14
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY0End
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_10_0_17 : part kit data 2 1 1 [9, 96, 258] (win p32_10 0 17) 163322630907325113210501755793189338362642953404319 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_10_17_34 : part kit data 2 1 1 [9, 96, 258] (win p32_10 17 17) 239762785297736142904264926457991324591770982776575 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_10_34_42 : part kit data 2 1 1 [9, 96, 258] (win p32_10 34 8) 88107987731480763352575898827235389842180285480335 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_10Join_17_42 : part kit data 2 1 1 [9, 96, 258] (win p32_10 17 25) 275204574942689909940899747655981464113884343140351 = true :=
  splitPart (i:=17) (n:=17) (m:=8) block3211_10_17_34 block3211_10_34_42 (by decide +kernel)
theorem block3211_10Join_0_42 : part kit data 2 1 1 [9, 96, 258] (win p32_10 0 42) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=25) block3211_10_0_17 block3211_10Join_17_42 (by decide +kernel)
theorem head3211_10 : [[9, 96, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_10) (n:=42) (by decide +kernel) block3211_10Join_0_42) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_10Unit : (win reps3 10 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 10 1 = [[9, 96, 258]] by decide +kernel]
  exact head3211_10
theorem block3211_11_0_16 : part kit data 2 1 1 [24, 65, 130] (win p32_11 0 16) 172099685273449725243382230310061085483661541769151 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_11_16_33 : part kit data 2 1 1 [24, 65, 130] (win p32_11 16 17) 283340411384520814082226411379889608593852102770015 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_11_33_37 : part kit data 2 1 1 [24, 65, 130] (win p32_11 33 4) 296525337474208147102352196881211611484838092505885 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_11Join_16_37 : part kit data 2 1 1 [24, 65, 130] (win p32_11 16 21) 298138472299089854303174621983573728022810143948639 = true :=
  splitPart (i:=16) (n:=17) (m:=4) block3211_11_16_33 block3211_11_33_37 (by decide +kernel)
theorem block3211_11Join_0_37 : part kit data 2 1 1 [24, 65, 130] (win p32_11 0 37) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=16) (m:=21) block3211_11_0_16 block3211_11Join_16_37 (by decide +kernel)
theorem head3211_11 : [[24, 65, 130]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_11) (n:=37) (by decide +kernel) block3211_11Join_0_37) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_11Unit : (win reps3 11 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 11 1 = [[24, 65, 130]] by decide +kernel]
  exact head3211_11
theorem block3211_12_0_16 : part kit data 2 1 1 [24, 96, 129] (win p32_12 0 16) 272010455093311187657115987824925876360251344649917 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_12_16_32 : part kit data 2 1 1 [24, 96, 129] (win p32_12 16 16) 14241355761856847717964282250790847149201251497403 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_12_32_36 : part kit data 2 1 1 [24, 96, 129] (win p32_12 32 4) 123193086173744760321864562973476148083841523307968 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_12Join_16_36 : part kit data 2 1 1 [24, 96, 129] (win p32_12 16 20) 137374318255423343998576264004252804124720294917627 = true :=
  splitPart (i:=16) (n:=16) (m:=4) block3211_12_16_32 block3211_12_32_36 (by decide +kernel)
theorem block3211_12Join_0_36 : part kit data 2 1 1 [24, 96, 129] (win p32_12 0 36) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=16) (m:=20) block3211_12_0_16 block3211_12Join_16_36 (by decide +kernel)
theorem head3211_12 : [[24, 96, 129]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_12) (n:=36) (by decide +kernel) block3211_12Join_0_36) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_12Unit : (win reps3 12 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 12 1 = [[24, 96, 129]] by decide +kernel]
  exact head3211_12
theorem block3211_13_0_17 : part kit data 2 1 1 [24, 129, 258] (win p32_13 0 17) 77253551650153962515437619931219165071639628867055 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_13_17_32 : part kit data 2 1 1 [24, 129, 258] (win p32_13 17 15) 303616237040634664014131061700531258813960142699519 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_13Join_0_32 : part kit data 2 1 1 [24, 129, 258] (win p32_13 0 32) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=15) block3211_13_0_17 block3211_13_17_32 (by decide +kernel)
theorem head3211_13 : [[24, 129, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_13) (n:=32) (by decide +kernel) block3211_13Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_13Unit : (win reps3 13 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 13 1 = [[24, 129, 258]] by decide +kernel]
  exact head3211_13
theorem block3211_14_0_17 : part kit data 2 1 1 [65, 130, 260] (win p32_14 0 17) 110561349462062759855468314102842279439305610870783 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_14_17_32 : part kit data 2 1 1 [65, 130, 260] (win p32_14 17 15) 357849931085517030351794457446064277851079006715790 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_14Join_0_32 : part kit data 2 1 1 [65, 130, 260] (win p32_14 0 32) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=15) block3211_14_0_17 block3211_14_17_32 (by decide +kernel)
theorem head3211_14 : [[65, 130, 260]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_14) (n:=32) (by decide +kernel) block3211_14Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_14Unit : (win reps3 14 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 14 1 = [[65, 130, 260]] by decide +kernel]
  exact head3211_14

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_15_0_17 : part kit data 2 1 1 [65, 130, 264] (win p32_15 0 17) 206888617695095269729306800590080548005863483242431 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_15_17_33 : part kit data 2 1 1 [65, 130, 264] (win p32_15 17 16) 365127108606648052766094299746108893600728980203863 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_15_33_38 : part kit data 2 1 1 [65, 130, 264] (win p32_15 33 5) 191664557459763953003068017292661623660388068687873 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_15Join_17_38 : part kit data 2 1 1 [65, 130, 264] (win p32_15 17 21) 368235118864843315031750743266639753041633091070295 = true :=
  splitPart (i:=17) (n:=16) (m:=5) block3211_15_17_33 block3211_15_33_38 (by decide +kernel)
theorem block3211_15Join_0_38 : part kit data 2 1 1 [65, 130, 264] (win p32_15 0 38) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=21) block3211_15_0_17 block3211_15Join_17_38 (by decide +kernel)
theorem head3211_15 : [[65, 130, 264]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_15) (n:=38) (by decide +kernel) block3211_15Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_15Unit : (win reps3 15 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 15 1 = [[65, 130, 264]] by decide +kernel]
  exact head3211_15
theorem block3211_16_0_16 : part kit data 2 1 1 [65, 144, 264] (win p32_16 0 16) 342127956682764462512815049277796615068244045197247 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_16_16_33 : part kit data 2 1 1 [65, 144, 264] (win p32_16 16 17) 341102293541237129952336251641546116308363748259455 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_16_33_38 : part kit data 2 1 1 [65, 144, 264] (win p32_16 33 5) 218564786760801502131590753456515204475311450694663 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_16Join_16_38 : part kit data 2 1 1 [65, 144, 264] (win p32_16 16 22) 371109105844610406981755148597259000859985281758847 = true :=
  splitPart (i:=16) (n:=17) (m:=5) block3211_16_16_33 block3211_16_33_38 (by decide +kernel)
theorem block3211_16Join_0_38 : part kit data 2 1 1 [65, 144, 264] (win p32_16 0 38) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=16) (m:=22) block3211_16_0_16 block3211_16Join_16_38 (by decide +kernel)
theorem head3211_16 : [[65, 144, 264]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_16) (n:=38) (by decide +kernel) block3211_16Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_16Unit : (win reps3 16 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 16 1 = [[65, 144, 264]] by decide +kernel]
  exact head3211_16
theorem block3211_17_0_17 : part kit data 2 1 1 [96, 144, 264] (win p32_17 0 17) 342213830847413365795162619394945207353670658686975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_17_17_32 : part kit data 2 1 1 [96, 144, 264] (win p32_17 17 15) 230913634814107631673713844823259159190064699520991 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_17Join_0_32 : part kit data 2 1 1 [96, 144, 264] (win p32_17 0 32) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=15) block3211_17_0_17 block3211_17_17_32 (by decide +kernel)
theorem head3211_17 : [[96, 144, 264]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_17) (n:=32) (by decide +kernel) block3211_17Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_17Unit : (win reps3 17 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 17 1 = [[96, 144, 264]] by decide +kernel]
  exact head3211_17

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book3211Join_0_2 : (win reps3 0 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=1) (m:=1) head3211_0Unit head3211_1Unit
theorem book3211Join_2_4 : (win reps3 2 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=2) (n:=1) (m:=1) head3211_2Unit head3211_3Unit
theorem book3211Join_0_4 : (win reps3 0 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=2) (m:=2) book3211Join_0_2 book3211Join_2_4
theorem book3211Join_4_6 : (win reps3 4 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=4) (n:=1) (m:=1) head3211_4Unit head3211_5Unit
theorem book3211Join_7_9 : (win reps3 7 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=7) (n:=1) (m:=1) head3211_7Unit head3211_8Unit
theorem book3211Join_6_9 : (win reps3 6 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=6) (n:=1) (m:=2) head3211_6Unit book3211Join_7_9
theorem book3211Join_4_9 : (win reps3 4 5).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=4) (n:=2) (m:=3) book3211Join_4_6 book3211Join_6_9
theorem book3211Join_0_9 : (win reps3 0 9).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=4) (m:=5) book3211Join_0_4 book3211Join_4_9
theorem book3211Join_9_11 : (win reps3 9 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=9) (n:=1) (m:=1) head3211_9Unit head3211_10Unit
theorem book3211Join_11_13 : (win reps3 11 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=11) (n:=1) (m:=1) head3211_11Unit head3211_12Unit
theorem book3211Join_9_13 : (win reps3 9 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=9) (n:=2) (m:=2) book3211Join_9_11 book3211Join_11_13
theorem book3211Join_13_15 : (win reps3 13 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=13) (n:=1) (m:=1) head3211_13Unit head3211_14Unit
theorem book3211Join_16_18 : (win reps3 16 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=16) (n:=1) (m:=1) head3211_16Unit head3211_17Unit
theorem book3211Join_15_18 : (win reps3 15 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=15) (n:=1) (m:=2) head3211_15Unit book3211Join_16_18
theorem book3211Join_13_18 : (win reps3 13 5).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=13) (n:=2) (m:=3) book3211Join_13_15 book3211Join_15_18
theorem book3211Join_9_18 : (win reps3 9 9).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=9) (n:=4) (m:=5) book3211Join_9_13 book3211Join_13_18
theorem book3211Join_0_18 : (win reps3 0 18).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=9) (m:=9) book3211Join_0_9 book3211Join_9_18
theorem book3211 : (kit.heads 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  endAll (xs:=reps3) (n:=18) (by decide +kernel) book3211Join_0_18

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_0_0_12 : part kit data 2 2 1 [9, 18] (win p22_0 0 12) 152139247962903928460875824190191178624776520331263 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_0_12_22 : part kit data 2 2 1 [9, 18] (win p22_0 12 10) 222005416504897468487621461074159030071378387816699 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_0Join_0_22 : part kit data 2 2 1 [9, 18] (win p22_0 0 22) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=12) (m:=10) block2221_0_0_12 block2221_0_12_22 (by decide +kernel)
theorem head2221_0 : [[9, 18]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_0) (n:=22) (by decide +kernel) block2221_0Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_0Unit : (win reps2 0 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 0 1 = [[9, 18]] by decide +kernel]
  exact head2221_0
theorem block2221_1_0_12 : part kit data 2 2 1 [9, 48] (win p22_1 0 12) 348914799458874772731979609561193563635754068475007 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_1_12_20 : part kit data 2 2 1 [9, 48] (win p22_1 12 8) 306591521544442121853520048893326222421493709999029 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_1Join_0_20 : part kit data 2 2 1 [9, 48] (win p22_1 0 20) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=12) (m:=8) block2221_1_0_12 block2221_1_12_20 (by decide +kernel)
theorem head2221_1 : [[9, 48]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_1) (n:=20) (by decide +kernel) block2221_1Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_1Unit : (win reps2 1 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 1 1 = [[9, 48]] by decide +kernel]
  exact head2221_1
theorem block2221_2_0_11 : part kit data 2 2 1 [9, 66] (win p22_2 0 11) 74225828128287785347509366400819382378934763187709 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_2_11_23 : part kit data 2 2 1 [9, 66] (win p22_2 11 12) 300649342805580603280363377450832740319945836811903 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_2Join_0_23 : part kit data 2 2 1 [9, 66] (win p22_2 0 23) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=11) (m:=12) block2221_2_0_11 block2221_2_11_23 (by decide +kernel)
theorem head2221_2 : [[9, 66]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_2) (n:=23) (by decide +kernel) block2221_2Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_2Unit : (win reps2 2 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 2 1 = [[9, 66]] by decide +kernel]
  exact head2221_2
theorem block2221_3_0_12 : part kit data 2 2 1 [9, 96] (win p22_3 0 12) 113426126553716871057631350003361883584319302106079 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_3_12_23 : part kit data 2 2 1 [9, 96] (win p22_3 12 11) 261464743146455762412133515275530678514485369607359 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_3Join_0_23 : part kit data 2 2 1 [9, 96] (win p22_3 0 23) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=12) (m:=11) block2221_3_0_12 block2221_3_12_23 (by decide +kernel)
theorem head2221_3 : [[9, 96]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_3) (n:=23) (by decide +kernel) block2221_3Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_3Unit : (win reps2 3 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 3 1 = [[9, 96]] by decide +kernel]
  exact head2221_3
theorem block2221_4_0_12 : part kit data 2 2 1 [9, 258] (win p22_4 0 12) 100831088892096641419750553925329521419020217548287 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_4_12_23 : part kit data 2 2 1 [9, 258] (win p22_4 12 11) 279189353617570835216798432446518596730472718995135 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_4Join_0_23 : part kit data 2 2 1 [9, 258] (win p22_4 0 23) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=12) (m:=11) block2221_4_0_12 block2221_4_12_23 (by decide +kernel)
theorem head2221_4 : [[9, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_4) (n:=23) (by decide +kernel) block2221_4Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_4Unit : (win reps2 4 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 4 1 = [[9, 258]] by decide +kernel]
  exact head2221_4
theorem block2221_5_0_12 : part kit data 2 2 1 [24, 65] (win p22_5 0 12) 122123666734819244164982819539110163031344247157175 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_5_12_20 : part kit data 2 2 1 [24, 65] (win p22_5 12 8) 275429086823458710316651677623393606536535802236488 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_5Join_0_20 : part kit data 2 2 1 [24, 65] (win p22_5 0 20) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=12) (m:=8) block2221_5_0_12 block2221_5_12_20 (by decide +kernel)
theorem head2221_5 : [[24, 65]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_5) (n:=20) (by decide +kernel) block2221_5Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_5Unit : (win reps2 5 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 5 1 = [[24, 65]] by decide +kernel]
  exact head2221_5
theorem block2221_6_0_14 : part kit data 2 2 1 [24, 96] (win p22_6 0 14) 163174167973129669818240920452487249215803316628367 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6_14_23 : part kit data 2 2 1 [24, 96] (win p22_6 14 9) 305444414540653512443964994360005985535428642100856 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6Join_0_23 : part kit data 2 2 1 [24, 96] (win p22_6 0 23) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=14) (m:=9) block2221_6_0_14 block2221_6_14_23 (by decide +kernel)
theorem head2221_6 : [[24, 96]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_6) (n:=23) (by decide +kernel) block2221_6Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_6Unit : (win reps2 6 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 6 1 = [[24, 96]] by decide +kernel]
  exact head2221_6
theorem block2221_7_0_12 : part kit data 2 2 1 [24, 129] (win p22_7 0 12) 51479027861101611029354790559335571140728469846013 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_7_12_22 : part kit data 2 2 1 [24, 129] (win p22_7 12 10) 322939604049328076798222691468210594077299842205698 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_7Join_0_22 : part kit data 2 2 1 [24, 129] (win p22_7 0 22) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=12) (m:=10) block2221_7_0_12 block2221_7_12_22 (by decide +kernel)
theorem head2221_7 : [[24, 129]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_7) (n:=22) (by decide +kernel) block2221_7Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_7Unit : (win reps2 7 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 7 1 = [[24, 129]] by decide +kernel]
  exact head2221_7

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_8_0_12 : part kit data 2 2 1 [65, 130] (win p22_8 0 12) 139229927519859674612075492218075077688652600437719 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_8_12_21 : part kit data 2 2 1 [65, 130] (win p22_8 12 9) 240760498186952132867934194243430816617761815401528 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_8Join_0_21 : part kit data 2 2 1 [65, 130] (win p22_8 0 21) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=12) (m:=9) block2221_8_0_12 block2221_8_12_21 (by decide +kernel)
theorem head2221_8 : [[65, 130]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_8) (n:=21) (by decide +kernel) block2221_8Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_8Unit : (win reps2 8 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 8 1 = [[65, 130]] by decide +kernel]
  exact head2221_8
theorem block2221_9_0_11 : part kit data 2 2 1 [65, 144] (win p22_9 0 11) 373014170991011838215768673707409290633722279752765 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_9_11_22 : part kit data 2 2 1 [65, 144] (win p22_9 11 11) 258537229640644136795596700981314733093249789292502 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_9Join_0_22 : part kit data 2 2 1 [65, 144] (win p22_9 0 22) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=11) (m:=11) block2221_9_0_11 block2221_9_11_22 (by decide +kernel)
theorem head2221_9 : [[65, 144]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_9) (n:=22) (by decide +kernel) block2221_9Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_9Unit : (win reps2 9 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 9 1 = [[65, 144]] by decide +kernel]
  exact head2221_9
theorem block2221_10_0_12 : part kit data 2 2 1 [96, 144] (win p22_10 0 12) 359883262869639792894188285309519100793901850225871 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_10_12_21 : part kit data 2 2 1 [96, 144] (win p22_10 12 9) 318280614601874973125346551871143323336535321170736 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_10Join_0_21 : part kit data 2 2 1 [96, 144] (win p22_10 0 21) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=12) (m:=9) block2221_10_0_12 block2221_10_12_21 (by decide +kernel)
theorem head2221_10 : [[96, 144]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_10) (n:=21) (by decide +kernel) block2221_10Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_10Unit : (win reps2 10 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 10 1 = [[96, 144]] by decide +kernel]
  exact head2221_10

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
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
theorem book2221Join_6_8 : (win reps2 6 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=6) (n:=1) (m:=1) head2221_6Unit head2221_7Unit
theorem book2221Join_5_8 : (win reps2 5 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=5) (n:=1) (m:=2) head2221_5Unit book2221Join_6_8
theorem book2221Join_9_11 : (win reps2 9 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=9) (n:=1) (m:=1) head2221_9Unit head2221_10Unit
theorem book2221Join_8_11 : (win reps2 8 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=8) (n:=1) (m:=2) head2221_8Unit book2221Join_9_11
theorem book2221Join_5_11 : (win reps2 5 6).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=5) (n:=3) (m:=3) book2221Join_5_8 book2221Join_8_11
theorem book2221Join_0_11 : (win reps2 0 11).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=5) (m:=6) book2221Join_0_5 book2221Join_5_11
theorem book2221 : (kit.heads 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  endAll (xs:=reps2) (n:=11) (by decide +kernel) book2221Join_0_11

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem allBook : Book kit data bundle :=
  dispatch kit data bundle book4300 book4210 book4111 book3310 book3220 book3211 book2221
theorem allPending : kit.Pending bundle := pending kit data bundle allFacts allBook

end EFL13M33Three.QuadNine.OddFour.Tables.Y0
namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open OddThree.OrbitRows
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem cellInput : OddFour.CellsOK kit := OddFour.Cells.Y0.asCells (K:=kit) (by decide +kernel)
theorem assembled : ∃ K : Slim.Kit roots, OddFour.CellsOK K ∧ K.Checked := by
  refine ⟨kit,cellInput,?_⟩
  intro a b c d hs q hq
  exact ⟨kit.lookup bundle a b q, allPending a b c d hs q hq⟩
end EFL13M33Three.QuadNine.OddFour.Tables.Y0
