module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY7G2
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY7G11
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_25_0_17 : part kit data 2 1 1 [12, 33, 384] (win p32_25 0 17) 395824280343523553882794332793797945424772857855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_25_17_34 : part kit data 2 1 1 [12, 33, 384] (win p32_25 17 17) 784361548782390758242715173115274840065187895295 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_25_34_39 : part kit data 2 1 1 [12, 33, 384] (win p32_25 34 5) 659566927105368714719839242932301837896385377251 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_25Join_17_39 : part kit data 2 1 1 [12, 33, 384] (win p32_25 17 22) 1438219485115595858589537621718043767696340678655 = true :=
  splitPart (i:=17) (n:=17) (m:=5) block3211_25_17_34 block3211_25_34_39 (by decide +kernel)
theorem block3211_25Join_0_39 : part kit data 2 1 1 [12, 33, 384] (win p32_25 0 39) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=17) (m:=22) block3211_25_0_17 block3211_25Join_17_39 (by decide +kernel)
theorem head3211_25 : [[12, 33, 384]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_25) (n:=39) (by decide +kernel) block3211_25Join_0_39) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_25Unit : (win reps3 25 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 25 1 = [[12, 33, 384]] by decide +kernel]
  exact head3211_25
theorem block3211_26_0_18 : part kit data 2 1 1 [12, 96, 384] (win p32_26 0 18) 1435783039467074520831196191719067240364628705279 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_26_18_25 : part kit data 2 1 1 [12, 96, 384] (win p32_26 18 7) 764858014404369775705790399137645515766675771903 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_26Join_0_25 : part kit data 2 1 1 [12, 96, 384] (win p32_26 0 25) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=7) block3211_26_0_18 block3211_26_18_25 (by decide +kernel)
theorem head3211_26 : [[12, 96, 384]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_26) (n:=25) (by decide +kernel) block3211_26Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_26Unit : (win reps3 26 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 26 1 = [[12, 96, 384]] by decide +kernel]
  exact head3211_26
theorem block3211_27_0_17 : part kit data 2 1 1 [17, 34, 72] (win p32_27 0 17) 272960728195904305512668948349029864256365918207 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_27_17_29 : part kit data 2 1 1 [17, 34, 72] (win p32_27 17 12) 1442677416878776580272266155789719699145353067519 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_27Join_0_29 : part kit data 2 1 1 [17, 34, 72] (win p32_27 0 29) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=17) (m:=12) block3211_27_0_17 block3211_27_17_29 (by decide +kernel)
theorem head3211_27 : [[17, 34, 72]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_27) (n:=29) (by decide +kernel) block3211_27Join_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_27Unit : (win reps3 27 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 27 1 = [[17, 34, 72]] by decide +kernel]
  exact head3211_27
theorem block3211_28_0_17 : part kit data 2 1 1 [17, 34, 136] (win p32_28 0 17) 1367255725240475392254891788624230646517642297343 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_28_17_28 : part kit data 2 1 1 [17, 34, 136] (win p32_28 17 11) 1082972244222719101834995767775694204285559953407 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_28Join_0_28 : part kit data 2 1 1 [17, 34, 136] (win p32_28 0 28) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=17) (m:=11) block3211_28_0_17 block3211_28_17_28 (by decide +kernel)
theorem head3211_28 : [[17, 34, 136]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_28) (n:=28) (by decide +kernel) block3211_28Join_0_28) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_28Unit : (win reps3 28 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 28 1 = [[17, 34, 136]] by decide +kernel]
  exact head3211_28
theorem block3211_29_0_17 : part kit data 2 1 1 [17, 34, 260] (win p32_29 0 17) 1461449130102726303146095402736175481911278305279 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_29_17_34 : part kit data 2 1 1 [17, 34, 260] (win p32_29 17 17) 1073376679244458024226091886204834354278020316151 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_29Join_0_34 : part kit data 2 1 1 [17, 34, 260] (win p32_29 0 34) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=17) (m:=17) block3211_29_0_17 block3211_29_17_34 (by decide +kernel)
theorem head3211_29 : [[17, 34, 260]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_29) (n:=34) (by decide +kernel) block3211_29Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_29Unit : (win reps3 29 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 29 1 = [[17, 34, 260]] by decide +kernel]
  exact head3211_29

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_30_0_19 : part kit data 2 1 1 [17, 34, 384] (win p32_30 0 19) 967662740321981968068205371868557767402160390143 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_30_19_24 : part kit data 2 1 1 [17, 34, 384] (win p32_30 19 5) 499547898841249486492528097654440911206306947565 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_30Join_0_24 : part kit data 2 1 1 [17, 34, 384] (win p32_30 0 24) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=19) (m:=5) block3211_30_0_19 block3211_30_19_24 (by decide +kernel)
theorem head3211_30 : [[17, 34, 384]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_30) (n:=24) (by decide +kernel) block3211_30Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_30Unit : (win reps3 30 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 30 1 = [[17, 34, 384]] by decide +kernel]
  exact head3211_30
theorem block3211_31_0_18 : part kit data 2 1 1 [17, 36, 72] (win p32_31 0 18) 1069721143888396241550795071257139005725517807615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_31_18_33 : part kit data 2 1 1 [17, 36, 72] (win p32_31 18 15) 496235807081283787726843145993595258902555726271 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_31Join_0_33 : part kit data 2 1 1 [17, 36, 72] (win p32_31 0 33) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=15) block3211_31_0_18 block3211_31_18_33 (by decide +kernel)
theorem head3211_31 : [[17, 36, 72]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_31) (n:=33) (by decide +kernel) block3211_31Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_31Unit : (win reps3 31 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 31 1 = [[17, 36, 72]] by decide +kernel]
  exact head3211_31
theorem block3211_32_0_17 : part kit data 2 1 1 [17, 36, 136] (win p32_32 0 17) 1362996277165280796673515366942786822349080494079 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_32_17_35 : part kit data 2 1 1 [17, 36, 136] (win p32_32 17 18) 1210171117368087462444615332689089835218821937151 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_32Join_0_35 : part kit data 2 1 1 [17, 36, 136] (win p32_32 0 35) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=17) (m:=18) block3211_32_0_17 block3211_32_17_35 (by decide +kernel)
theorem head3211_32 : [[17, 36, 136]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_32) (n:=35) (by decide +kernel) block3211_32Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_32Unit : (win reps3 32 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 32 1 = [[17, 36, 136]] by decide +kernel]
  exact head3211_32
theorem block3211_33_0_18 : part kit data 2 1 1 [17, 36, 384] (win p32_33 0 18) 821697345003502824145444939855312357267823132671 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_33_18_33 : part kit data 2 1 1 [17, 36, 384] (win p32_33 18 15) 692928708529191495926540204023890533312750405631 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_33Join_0_33 : part kit data 2 1 1 [17, 36, 384] (win p32_33 0 33) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=15) block3211_33_0_18 block3211_33_18_33 (by decide +kernel)
theorem head3211_33 : [[17, 36, 384]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_33) (n:=33) (by decide +kernel) block3211_33Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_33Unit : (win reps3 33 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 33 1 = [[17, 36, 384]] by decide +kernel]
  exact head3211_33
theorem block3211_34_0_17 : part kit data 2 1 1 [17, 96, 384] (win p32_34 0 17) 1347130480697641331724129169746556041040003858431 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_34_17_30 : part kit data 2 1 1 [17, 96, 384] (win p32_34 17 13) 532563878301978366561973937592272459955008865279 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_34Join_0_30 : part kit data 2 1 1 [17, 96, 384] (win p32_34 0 30) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=17) (m:=13) block3211_34_0_17 block3211_34_17_30 (by decide +kernel)
theorem head3211_34 : [[17, 96, 384]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_34) (n:=30) (by decide +kernel) block3211_34Join_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_34Unit : (win reps3 34 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 34 1 = [[17, 96, 384]] by decide +kernel]
  exact head3211_34

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_35_0_16 : part kit data 2 1 1 [20, 33, 66] (win p32_35 0 16) 707483085025960061305139795364560454171278415871 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_35_16_32 : part kit data 2 1 1 [20, 33, 66] (win p32_35 16 16) 1256410045073088974132792142604016018776384994271 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_35Join_0_32 : part kit data 2 1 1 [20, 33, 66] (win p32_35 0 32) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=16) (m:=16) block3211_35_0_16 block3211_35_16_32 (by decide +kernel)
theorem head3211_35 : [[20, 33, 66]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_35) (n:=32) (by decide +kernel) block3211_35Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_35Unit : (win reps3 35 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 35 1 = [[20, 33, 66]] by decide +kernel]
  exact head3211_35
theorem block3211_36_0_17 : part kit data 2 1 1 [20, 33, 72] (win p32_36 0 17) 1068607099317230897256574213343552763576262328319 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_36_17_34 : part kit data 2 1 1 [20, 33, 72] (win p32_36 17 17) 724059907956993053742056353456452107739195847615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_36_34_37 : part kit data 2 1 1 [20, 33, 72] (win p32_36 34 3) 548124444546988251306340700162063906382055473946 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_36Join_17_37 : part kit data 2 1 1 [20, 33, 72] (win p32_36 17 20) 724059908733262203280447223841018004067030217663 = true :=
  splitPart (i:=17) (n:=17) (m:=3) block3211_36_17_34 block3211_36_34_37 (by decide +kernel)
theorem block3211_36Join_0_37 : part kit data 2 1 1 [20, 33, 72] (win p32_36 0 37) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=17) (m:=20) block3211_36_0_17 block3211_36Join_17_37 (by decide +kernel)
theorem head3211_36 : [[20, 33, 72]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_36) (n:=37) (by decide +kernel) block3211_36Join_0_37) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_36Unit : (win reps3 36 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 36 1 = [[20, 33, 72]] by decide +kernel]
  exact head3211_36
theorem block3211_37_0_17 : part kit data 2 1 1 [20, 33, 130] (win p32_37 0 17) 726780348882390121685001534996404640137611280383 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_37_17_29 : part kit data 2 1 1 [20, 33, 130] (win p32_37 17 12) 1054624452032057589269954222707188283136204591615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_37Join_0_29 : part kit data 2 1 1 [20, 33, 130] (win p32_37 0 29) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=17) (m:=12) block3211_37_0_17 block3211_37_17_29 (by decide +kernel)
theorem head3211_37 : [[20, 33, 130]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_37) (n:=29) (by decide +kernel) block3211_37Join_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_37Unit : (win reps3 37 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 37 1 = [[20, 33, 130]] by decide +kernel]
  exact head3211_37
theorem block3211_38_0_18 : part kit data 2 1 1 [20, 33, 136] (win p32_38 0 18) 636418632444771723311890288296168522120049983487 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_38_18_30 : part kit data 2 1 1 [20, 33, 136] (win p32_38 18 12) 1431665287311783814420214359423363643383544615935 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_38Join_0_30 : part kit data 2 1 1 [20, 33, 136] (win p32_38 0 30) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=12) block3211_38_0_18 block3211_38_18_30 (by decide +kernel)
theorem head3211_38 : [[20, 33, 136]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_38) (n:=30) (by decide +kernel) block3211_38Join_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_38Unit : (win reps3 38 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 38 1 = [[20, 33, 136]] by decide +kernel]
  exact head3211_38
theorem block3211_39_0_18 : part kit data 2 1 1 [20, 33, 258] (win p32_39 0 18) 1438263301827853441974146630295002059099592450047 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_39_18_32 : part kit data 2 1 1 [20, 33, 258] (win p32_39 18 14) 447165771398229988549817840532628627072063126527 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_39Join_0_32 : part kit data 2 1 1 [20, 33, 258] (win p32_39 0 32) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=14) block3211_39_0_18 block3211_39_18_32 (by decide +kernel)
theorem head3211_39 : [[20, 33, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_39) (n:=32) (by decide +kernel) block3211_39Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_39Unit : (win reps3 39 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 39 1 = [[20, 33, 258]] by decide +kernel]
  exact head3211_39

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_40_0_17 : part kit data 2 1 1 [20, 33, 384] (win p32_40 0 17) 1346184099685226790024938470127017356538664714239 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_40_17_30 : part kit data 2 1 1 [20, 33, 384] (win p32_40 17 13) 543498162493753574013560502349169287077270262783 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_40Join_0_30 : part kit data 2 1 1 [20, 33, 384] (win p32_40 0 30) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=17) (m:=13) block3211_40_0_17 block3211_40_17_30 (by decide +kernel)
theorem head3211_40 : [[20, 33, 384]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_40) (n:=30) (by decide +kernel) block3211_40Join_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_40Unit : (win reps3 40 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 40 1 = [[20, 33, 384]] by decide +kernel]
  exact head3211_40
theorem block3211_41_0_18 : part kit data 2 1 1 [20, 65, 130] (win p32_41 0 18) 1070412183197489029742011731538723550384177020927 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_41_18_29 : part kit data 2 1 1 [20, 65, 130] (win p32_41 18 11) 723825042870832907664527728679882791007071149055 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_41Join_0_29 : part kit data 2 1 1 [20, 65, 130] (win p32_41 0 29) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=11) block3211_41_0_18 block3211_41_18_29 (by decide +kernel)
theorem head3211_41 : [[20, 65, 130]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_41) (n:=29) (by decide +kernel) block3211_41Join_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_41Unit : (win reps3 41 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 41 1 = [[20, 65, 130]] by decide +kernel]
  exact head3211_41
theorem block3211_42_0_17 : part kit data 2 1 1 [20, 65, 136] (win p32_42 0 17) 1422085723507976355041175052306266603753664380927 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_42_17_33 : part kit data 2 1 1 [20, 65, 136] (win p32_42 17 16) 724673836503031625109616893498684796064010515439 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_42Join_0_33 : part kit data 2 1 1 [20, 65, 136] (win p32_42 0 33) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=17) (m:=16) block3211_42_0_17 block3211_42_17_33 (by decide +kernel)
theorem head3211_42 : [[20, 65, 136]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_42) (n:=33) (by decide +kernel) block3211_42Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_42Unit : (win reps3 42 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 42 1 = [[20, 65, 136]] by decide +kernel]
  exact head3211_42
theorem block3211_43_0_17 : part kit data 2 1 1 [20, 65, 384] (win p32_43 0 17) 87365640339242144934045671506104226833888100351 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_43_17_34 : part kit data 2 1 1 [20, 65, 384] (win p32_43 17 17) 1437026219494020867292996644168611788369260013567 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_43Join_0_34 : part kit data 2 1 1 [20, 65, 384] (win p32_43 0 34) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=17) (m:=17) block3211_43_0_17 block3211_43_17_34 (by decide +kernel)
theorem head3211_43 : [[20, 65, 384]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_43) (n:=34) (by decide +kernel) block3211_43Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_43Unit : (win reps3 43 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 43 1 = [[20, 65, 384]] by decide +kernel]
  exact head3211_43
theorem block3211_44_0_18 : part kit data 2 1 1 [20, 72, 384] (win p32_44 0 18) 887391252591669532705752142700333419608095587327 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_44_18_27 : part kit data 2 1 1 [20, 72, 384] (win p32_44 18 9) 591316122213409106964626999652757146378151184319 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_44Join_0_27 : part kit data 2 1 1 [20, 72, 384] (win p32_44 0 27) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=9) block3211_44_0_18 block3211_44_18_27 (by decide +kernel)
theorem head3211_44 : [[20, 72, 384]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_44) (n:=27) (by decide +kernel) block3211_44Join_0_27) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_44Unit : (win reps3 44 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 44 1 = [[20, 72, 384]] by decide +kernel]
  exact head3211_44

end EFL13M33Three.QuadNine.OddFour.Tables.Y7
