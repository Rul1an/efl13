module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY7G2
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY7G11
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY7G18
@[expose] public section
set_option Elab.async false

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_32_0_35 : part kit data 2 2 0 [17, 36, 136] (win p32_32 0 35) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_32 : [[17, 36, 136]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_32) (n:=35) (by decide +kernel) block3220_32_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_32Unit : (win reps3 32 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 32 1 = [[17, 36, 136]] by decide +kernel]
  exact head3220_32
theorem block3220_33_0_33 : part kit data 2 2 0 [17, 36, 384] (win p32_33 0 33) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_33 : [[17, 36, 384]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_33) (n:=33) (by decide +kernel) block3220_33_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_33Unit : (win reps3 33 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 33 1 = [[17, 36, 384]] by decide +kernel]
  exact head3220_33
theorem block3220_34_0_30 : part kit data 2 2 0 [17, 96, 384] (win p32_34 0 30) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_34 : [[17, 96, 384]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_34) (n:=30) (by decide +kernel) block3220_34_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_34Unit : (win reps3 34 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 34 1 = [[17, 96, 384]] by decide +kernel]
  exact head3220_34
theorem block3220_35_0_32 : part kit data 2 2 0 [20, 33, 66] (win p32_35 0 32) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_35 : [[20, 33, 66]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_35) (n:=32) (by decide +kernel) block3220_35_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_35Unit : (win reps3 35 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 35 1 = [[20, 33, 66]] by decide +kernel]
  exact head3220_35
theorem block3220_36_0_36 : part kit data 2 2 0 [20, 33, 72] (win p32_36 0 36) 1461501637245832326473450216850439367797990490111 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_36_36_37 : part kit data 2 2 0 [20, 33, 72] (win p32_36 36 1) 548074264456761372035334536944633111173273747480 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_36Join_0_37 : part kit data 2 2 0 [20, 33, 72] (win p32_36 0 37) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=36) (m:=1) block3220_36_0_36 block3220_36_36_37 (by decide +kernel)
theorem head3220_36 : [[20, 33, 72]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_36) (n:=37) (by decide +kernel) block3220_36Join_0_37) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_36Unit : (win reps3 36 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 36 1 = [[20, 33, 72]] by decide +kernel]
  exact head3220_36
theorem block3220_37_0_29 : part kit data 2 2 0 [20, 33, 130] (win p32_37 0 29) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_37 : [[20, 33, 130]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_37) (n:=29) (by decide +kernel) block3220_37_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_37Unit : (win reps3 37 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 37 1 = [[20, 33, 130]] by decide +kernel]
  exact head3220_37
theorem block3220_38_0_30 : part kit data 2 2 0 [20, 33, 136] (win p32_38 0 30) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_38 : [[20, 33, 136]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_38) (n:=30) (by decide +kernel) block3220_38_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_38Unit : (win reps3 38 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 38 1 = [[20, 33, 136]] by decide +kernel]
  exact head3220_38
theorem block3220_39_0_32 : part kit data 2 2 0 [20, 33, 258] (win p32_39 0 32) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_39 : [[20, 33, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_39) (n:=32) (by decide +kernel) block3220_39_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_39Unit : (win reps3 39 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 39 1 = [[20, 33, 258]] by decide +kernel]
  exact head3220_39

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_40_0_30 : part kit data 2 2 0 [20, 33, 384] (win p32_40 0 30) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_40 : [[20, 33, 384]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_40) (n:=30) (by decide +kernel) block3220_40_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_40Unit : (win reps3 40 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 40 1 = [[20, 33, 384]] by decide +kernel]
  exact head3220_40
theorem block3220_41_0_29 : part kit data 2 2 0 [20, 65, 130] (win p32_41 0 29) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_41 : [[20, 65, 130]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_41) (n:=29) (by decide +kernel) block3220_41_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_41Unit : (win reps3 41 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 41 1 = [[20, 65, 130]] by decide +kernel]
  exact head3220_41
theorem block3220_42_0_33 : part kit data 2 2 0 [20, 65, 136] (win p32_42 0 33) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_42 : [[20, 65, 136]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_42) (n:=33) (by decide +kernel) block3220_42_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_42Unit : (win reps3 42 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 42 1 = [[20, 65, 136]] by decide +kernel]
  exact head3220_42
theorem block3220_43_0_34 : part kit data 2 2 0 [20, 65, 384] (win p32_43 0 34) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_43 : [[20, 65, 384]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_43) (n:=34) (by decide +kernel) block3220_43_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_43Unit : (win reps3 43 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 43 1 = [[20, 65, 384]] by decide +kernel]
  exact head3220_43
theorem block3220_44_0_27 : part kit data 2 2 0 [20, 72, 384] (win p32_44 0 27) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_44 : [[20, 72, 384]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_44) (n:=27) (by decide +kernel) block3220_44_0_27) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_44Unit : (win reps3 44 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 44 1 = [[20, 72, 384]] by decide +kernel]
  exact head3220_44
theorem block3220_45_0_33 : part kit data 2 2 0 [20, 96, 384] (win p32_45 0 33) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_45 : [[20, 96, 384]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_45) (n:=33) (by decide +kernel) block3220_45_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_45Unit : (win reps3 45 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 45 1 = [[20, 96, 384]] by decide +kernel]
  exact head3220_45
theorem block3220_46_0_35 : part kit data 2 2 0 [33, 66, 136] (win p32_46 0 35) 1432956683476783720582519113327293115828765982719 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_46_35_37 : part kit data 2 2 0 [33, 66, 136] (win p32_46 35 2) 393921190753578316118497147343153203455747986273 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_46Join_0_37 : part kit data 2 2 0 [33, 66, 136] (win p32_46 0 37) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=35) (m:=2) block3220_46_0_35 block3220_46_35_37 (by decide +kernel)
theorem head3220_46 : [[33, 66, 136]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_46) (n:=37) (by decide +kernel) block3220_46Join_0_37) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_46Unit : (win reps3 46 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 46 1 = [[33, 66, 136]] by decide +kernel]
  exact head3220_46
theorem block3220_47_0_32 : part kit data 2 2 0 [33, 66, 384] (win p32_47 0 32) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_47 : [[33, 66, 384]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_47) (n:=32) (by decide +kernel) block3220_47_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_47Unit : (win reps3 47 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 47 1 = [[33, 66, 384]] by decide +kernel]
  exact head3220_47

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_48_0_32 : part kit data 2 2 0 [33, 72, 130] (win p32_48 0 32) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_48 : [[33, 72, 130]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_48) (n:=32) (by decide +kernel) block3220_48_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_48Unit : (win reps3 48 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 48 1 = [[33, 72, 130]] by decide +kernel]
  exact head3220_48
theorem block3220_49_0_34 : part kit data 2 2 0 [33, 72, 258] (win p32_49 0 34) 730394006742274969131576484824232069586049040383 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_49_34_36 : part kit data 2 2 0 [33, 72, 258] (win p32_49 34 2) 1279209770892481506653863232625225545124738781297 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_49Join_0_36 : part kit data 2 2 0 [33, 72, 258] (win p32_49 0 36) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=34) (m:=2) block3220_49_0_34 block3220_49_34_36 (by decide +kernel)
theorem head3220_49 : [[33, 72, 258]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_49) (n:=36) (by decide +kernel) block3220_49Join_0_36) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_49Unit : (win reps3 49 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 49 1 = [[33, 72, 258]] by decide +kernel]
  exact head3220_49
theorem block3220_50_0_30 : part kit data 2 2 0 [33, 72, 260] (win p32_50 0 30) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_50 : [[33, 72, 260]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_50) (n:=30) (by decide +kernel) block3220_50_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_50Unit : (win reps3 50 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 50 1 = [[33, 72, 260]] by decide +kernel]
  exact head3220_50
theorem block3220_51_0_35 : part kit data 2 2 0 [33, 72, 384] (win p32_51 0 35) 1367303289612309566053837958732616340654671265791 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_51_35_37 : part kit data 2 2 0 [33, 72, 384] (win p32_51 35 2) 94266295301636107680998932345712028656024420788 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem block3220_51Join_0_37 : part kit data 2 2 0 [33, 72, 384] (win p32_51 0 37) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=35) (m:=2) block3220_51_0_35 block3220_51_35_37 (by decide +kernel)
theorem head3220_51 : [[33, 72, 384]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_51) (n:=37) (by decide +kernel) block3220_51Join_0_37) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_51Unit : (win reps3 51 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 51 1 = [[33, 72, 384]] by decide +kernel]
  exact head3220_51
theorem block3220_52_0_31 : part kit data 2 2 0 [33, 136, 260] (win p32_52 0 31) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_52 : [[33, 136, 260]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_52) (n:=31) (by decide +kernel) block3220_52_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_52Unit : (win reps3 52 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 52 1 = [[33, 136, 260]] by decide +kernel]
  exact head3220_52
theorem block3220_53_0_27 : part kit data 2 2 0 [36, 72, 384] (win p32_53 0 27) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_53 : [[36, 72, 384]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_53) (n:=27) (by decide +kernel) block3220_53_0_27) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_53Unit : (win reps3 53 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 53 1 = [[36, 72, 384]] by decide +kernel]
  exact head3220_53

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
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
theorem book3220Join_14_16 : (win reps3 14 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=14) (n:=1) (m:=1) head3220_14Unit head3220_15Unit
theorem book3220Join_13_16 : (win reps3 13 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=13) (n:=1) (m:=2) head3220_13Unit book3220Join_14_16
theorem book3220Join_16_18 : (win reps3 16 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=16) (n:=1) (m:=1) head3220_16Unit head3220_17Unit
theorem book3220Join_18_20 : (win reps3 18 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=18) (n:=1) (m:=1) head3220_18Unit head3220_19Unit
theorem book3220Join_16_20 : (win reps3 16 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=16) (n:=2) (m:=2) book3220Join_16_18 book3220Join_18_20
theorem book3220Join_13_20 : (win reps3 13 7).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=13) (n:=3) (m:=4) book3220Join_13_16 book3220Join_16_20
theorem book3220Join_21_23 : (win reps3 21 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=21) (n:=1) (m:=1) head3220_21Unit head3220_22Unit
theorem book3220Join_20_23 : (win reps3 20 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=20) (n:=1) (m:=2) head3220_20Unit book3220Join_21_23
theorem book3220Join_23_25 : (win reps3 23 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=23) (n:=1) (m:=1) head3220_23Unit head3220_24Unit
theorem book3220Join_25_27 : (win reps3 25 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=25) (n:=1) (m:=1) head3220_25Unit head3220_26Unit
theorem book3220Join_23_27 : (win reps3 23 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=23) (n:=2) (m:=2) book3220Join_23_25 book3220Join_25_27
theorem book3220Join_20_27 : (win reps3 20 7).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=20) (n:=3) (m:=4) book3220Join_20_23 book3220Join_23_27
theorem book3220Join_13_27 : (win reps3 13 14).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=13) (n:=7) (m:=7) book3220Join_13_20 book3220Join_20_27
theorem book3220Join_0_27 : (win reps3 0 27).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=0) (n:=13) (m:=14) book3220Join_0_13 book3220Join_13_27
theorem book3220Join_28_30 : (win reps3 28 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=28) (n:=1) (m:=1) head3220_28Unit head3220_29Unit
theorem book3220Join_27_30 : (win reps3 27 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=27) (n:=1) (m:=2) head3220_27Unit book3220Join_28_30
theorem book3220Join_31_33 : (win reps3 31 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=31) (n:=1) (m:=1) head3220_31Unit head3220_32Unit
theorem book3220Join_30_33 : (win reps3 30 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=30) (n:=1) (m:=2) head3220_30Unit book3220Join_31_33
theorem book3220Join_27_33 : (win reps3 27 6).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=27) (n:=3) (m:=3) book3220Join_27_30 book3220Join_30_33
theorem book3220Join_34_36 : (win reps3 34 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=34) (n:=1) (m:=1) head3220_34Unit head3220_35Unit
theorem book3220Join_33_36 : (win reps3 33 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=33) (n:=1) (m:=2) head3220_33Unit book3220Join_34_36
theorem book3220Join_36_38 : (win reps3 36 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=36) (n:=1) (m:=1) head3220_36Unit head3220_37Unit
theorem book3220Join_38_40 : (win reps3 38 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=38) (n:=1) (m:=1) head3220_38Unit head3220_39Unit
theorem book3220Join_36_40 : (win reps3 36 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=36) (n:=2) (m:=2) book3220Join_36_38 book3220Join_38_40
theorem book3220Join_33_40 : (win reps3 33 7).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=33) (n:=3) (m:=4) book3220Join_33_36 book3220Join_36_40
theorem book3220Join_27_40 : (win reps3 27 13).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=27) (n:=6) (m:=7) book3220Join_27_33 book3220Join_33_40
theorem book3220Join_41_43 : (win reps3 41 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=41) (n:=1) (m:=1) head3220_41Unit head3220_42Unit
theorem book3220Join_40_43 : (win reps3 40 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=40) (n:=1) (m:=2) head3220_40Unit book3220Join_41_43
theorem book3220Join_43_45 : (win reps3 43 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=43) (n:=1) (m:=1) head3220_43Unit head3220_44Unit
theorem book3220Join_45_47 : (win reps3 45 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=45) (n:=1) (m:=1) head3220_45Unit head3220_46Unit
theorem book3220Join_43_47 : (win reps3 43 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=43) (n:=2) (m:=2) book3220Join_43_45 book3220Join_45_47
theorem book3220Join_40_47 : (win reps3 40 7).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=40) (n:=3) (m:=4) book3220Join_40_43 book3220Join_43_47
theorem book3220Join_48_50 : (win reps3 48 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=48) (n:=1) (m:=1) head3220_48Unit head3220_49Unit
theorem book3220Join_47_50 : (win reps3 47 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=47) (n:=1) (m:=2) head3220_47Unit book3220Join_48_50
theorem book3220Join_50_52 : (win reps3 50 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=50) (n:=1) (m:=1) head3220_50Unit head3220_51Unit
theorem book3220Join_52_54 : (win reps3 52 2).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=52) (n:=1) (m:=1) head3220_52Unit head3220_53Unit
theorem book3220Join_50_54 : (win reps3 50 4).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=50) (n:=2) (m:=2) book3220Join_50_52 book3220Join_52_54
theorem book3220Join_47_54 : (win reps3 47 7).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=47) (n:=3) (m:=4) book3220Join_47_50 book3220Join_50_54
theorem book3220Join_40_54 : (win reps3 40 14).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=40) (n:=7) (m:=7) book3220Join_40_47 book3220Join_47_54
theorem book3220Join_27_54 : (win reps3 27 27).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=27) (n:=13) (m:=14) book3220Join_27_40 book3220Join_40_54
theorem book3220Join_0_54 : (win reps3 0 54).all (rowCheck kit data bundle 3 2 2 0) = true :=
  splitAll (i:=0) (n:=27) (m:=27) book3220Join_0_27 book3220Join_27_54
theorem book3220 : (kit.heads 3).all (rowCheck kit data bundle 3 2 2 0) = true :=
  endAll (xs:=reps3) (n:=54) (by decide +kernel) book3220Join_0_54

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_0_0_19 : part kit data 2 1 1 [3, 12, 96] (win p32_0 0 19) 1461501637330902918203684832716283019655932542975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem head3211_0 : [[3, 12, 96]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_0) (n:=19) (by decide +kernel) block3211_0_0_19) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_0Unit : (win reps3 0 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 0 1 = [[3, 12, 96]] by decide +kernel]
  exact head3211_0
theorem block3211_1_0_19 : part kit data 2 1 1 [3, 20, 72] (win p32_1 0 19) 1368462574128606115742870117679317650042878163967 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_1_19_24 : part kit data 2 1 1 [3, 20, 72] (win p32_1 19 5) 150206513267039994011103221606902835144124391070 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_1Join_0_24 : part kit data 2 1 1 [3, 20, 72] (win p32_1 0 24) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=19) (m:=5) block3211_1_0_19 block3211_1_19_24 (by decide +kernel)
theorem head3211_1 : [[3, 20, 72]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_1) (n:=24) (by decide +kernel) block3211_1Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_1Unit : (win reps3 1 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 1 1 = [[3, 20, 72]] by decide +kernel]
  exact head3211_1
theorem block3211_2_0_19 : part kit data 2 1 1 [3, 20, 96] (win p32_2 0 19) 1438442317660237309143590856374773216679414464511 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_2_19_25 : part kit data 2 1 1 [3, 20, 96] (win p32_2 19 6) 862996722857064266232243788545058116701235176959 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_2Join_0_25 : part kit data 2 1 1 [3, 20, 96] (win p32_2 0 25) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=19) (m:=6) block3211_2_0_19 block3211_2_19_25 (by decide +kernel)
theorem head3211_2 : [[3, 20, 96]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_2) (n:=25) (by decide +kernel) block3211_2Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_2Unit : (win reps3 2 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 2 1 = [[3, 20, 96]] by decide +kernel]
  exact head3211_2
theorem block3211_3_0_18 : part kit data 2 1 1 [3, 36, 72] (win p32_3 0 18) 1457219735677193109964396859743761994662547554303 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_3_18_25 : part kit data 2 1 1 [3, 36, 72] (win p32_3 18 7) 15764172737626944035866018933602666258265555903 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_3Join_0_25 : part kit data 2 1 1 [3, 36, 72] (win p32_3 0 25) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=7) block3211_3_0_18 block3211_3_18_25 (by decide +kernel)
theorem head3211_3 : [[3, 36, 72]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_3) (n:=25) (by decide +kernel) block3211_3Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_3Unit : (win reps3 3 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 3 1 = [[3, 36, 72]] by decide +kernel]
  exact head3211_3
theorem block3211_4_0_17 : part kit data 2 1 1 [3, 36, 136] (win p32_4 0 17) 723159477717048595481704864680663300641524217855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_4_17_27 : part kit data 2 1 1 [3, 36, 136] (win p32_4 17 10) 1390059227808173660721266851217228327342724571135 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_4Join_0_27 : part kit data 2 1 1 [3, 36, 136] (win p32_4 0 27) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=17) (m:=10) block3211_4_0_17 block3211_4_17_27 (by decide +kernel)
theorem head3211_4 : [[3, 36, 136]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_4) (n:=27) (by decide +kernel) block3211_4Join_0_27) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_4Unit : (win reps3 4 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 4 1 = [[3, 36, 136]] by decide +kernel]
  exact head3211_4

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_5_0_19 : part kit data 2 1 1 [3, 36, 384] (win p32_5 0 19) 1176046523603405792508421269166830066649394053119 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_5_19_23 : part kit data 2 1 1 [3, 36, 384] (win p32_5 19 4) 285537387061646964186154402473342576352655573343 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_5Join_0_23 : part kit data 2 1 1 [3, 36, 384] (win p32_5 0 23) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=19) (m:=4) block3211_5_0_19 block3211_5_19_23 (by decide +kernel)
theorem head3211_5 : [[3, 36, 384]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_5) (n:=23) (by decide +kernel) block3211_5Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_5Unit : (win reps3 5 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 5 1 = [[3, 36, 384]] by decide +kernel]
  exact head3211_5
theorem block3211_6_0_21 : part kit data 2 1 1 [3, 96, 384] (win p32_6 0 21) 730750818665446266804983881530512979331637051391 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_6_21_22 : part kit data 2 1 1 [3, 96, 384] (win p32_6 21 1) 739314566158551505941485988446592844344034591205 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_6Join_0_22 : part kit data 2 1 1 [3, 96, 384] (win p32_6 0 22) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=21) (m:=1) block3211_6_0_21 block3211_6_21_22 (by decide +kernel)
theorem head3211_6 : [[3, 96, 384]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_6) (n:=22) (by decide +kernel) block3211_6Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_6Unit : (win reps3 6 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 6 1 = [[3, 96, 384]] by decide +kernel]
  exact head3211_6
theorem block3211_7_0_17 : part kit data 2 1 1 [5, 10, 96] (win p32_7 0 17) 1091592837600279404584301577711737145698815547389 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_7_17_33 : part kit data 2 1 1 [5, 10, 96] (win p32_7 17 16) 536644949047628178239667305071522524287524143103 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_7Join_0_33 : part kit data 2 1 1 [5, 10, 96] (win p32_7 0 33) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=17) (m:=16) block3211_7_0_17 block3211_7_17_33 (by decide +kernel)
theorem head3211_7 : [[5, 10, 96]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_7) (n:=33) (by decide +kernel) block3211_7Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_7Unit : (win reps3 7 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 7 1 = [[5, 10, 96]] by decide +kernel]
  exact head3211_7
theorem block3211_8_0_18 : part kit data 2 1 1 [5, 18, 72] (win p32_8 0 18) 1254193058485795711778181357079510761110190882751 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_8_18_32 : part kit data 2 1 1 [5, 18, 72] (win p32_8 18 14) 1075876620451702601123024384343769552188867868671 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_8Join_0_32 : part kit data 2 1 1 [5, 18, 72] (win p32_8 0 32) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=14) block3211_8_0_18 block3211_8_18_32 (by decide +kernel)
theorem head3211_8 : [[5, 18, 72]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_8) (n:=32) (by decide +kernel) block3211_8Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_8Unit : (win reps3 8 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 8 1 = [[5, 18, 72]] by decide +kernel]
  exact head3211_8
theorem block3211_9_0_17 : part kit data 2 1 1 [5, 18, 96] (win p32_9 0 17) 1047238678409161704857243813670688775785274146815 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_9_17_34 : part kit data 2 1 1 [5, 18, 96] (win p32_9 17 17) 603652317849462896876561424196129822160013219839 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_9_34_36 : part kit data 2 1 1 [5, 18, 96] (win p32_9 34 2) 356945399184144957645056292681950450994808330 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_9Join_17_36 : part kit data 2 1 1 [5, 18, 96] (win p32_9 17 19) 603652407769161432484325637261153992079621216255 = true :=
  splitPart (i:=17) (n:=17) (m:=2) block3211_9_17_34 block3211_9_34_36 (by decide +kernel)
theorem block3211_9Join_0_36 : part kit data 2 1 1 [5, 18, 96] (win p32_9 0 36) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=17) (m:=19) block3211_9_0_17 block3211_9Join_17_36 (by decide +kernel)
theorem head3211_9 : [[5, 18, 96]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_9) (n:=36) (by decide +kernel) block3211_9Join_0_36) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_9Unit : (win reps3 9 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 9 1 = [[5, 18, 96]] by decide +kernel]
  exact head3211_9

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_10_0_17 : part kit data 2 1 1 [5, 24, 34] (win p32_10 0 17) 994746329431582178340021019238169964482119319551 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_10_17_31 : part kit data 2 1 1 [5, 24, 34] (win p32_10 17 14) 1278243716634491478625951437741991720502454778879 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_10Join_0_31 : part kit data 2 1 1 [5, 24, 34] (win p32_10 0 31) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=17) (m:=14) block3211_10_0_17 block3211_10_17_31 (by decide +kernel)
theorem head3211_10 : [[5, 24, 34]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_10) (n:=31) (by decide +kernel) block3211_10Join_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_10Unit : (win reps3 10 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 10 1 = [[5, 24, 34]] by decide +kernel]
  exact head3211_10
theorem block3211_11_0_17 : part kit data 2 1 1 [5, 24, 66] (win p32_11 0 17) 360781453330224290146660675688221848290400927743 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_11_17_33 : part kit data 2 1 1 [5, 24, 66] (win p32_11 17 16) 1455367323129199676051546432449862713507783179007 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_11_33_36 : part kit data 2 1 1 [5, 24, 66] (win p32_11 33 3) 50307797406400909606237280649855744853027677 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_11Join_17_36 : part kit data 2 1 1 [5, 24, 66] (win p32_11 17 19) 1455411924981489524873638005952983170607031974911 = true :=
  splitPart (i:=17) (n:=16) (m:=3) block3211_11_17_33 block3211_11_33_36 (by decide +kernel)
theorem block3211_11Join_0_36 : part kit data 2 1 1 [5, 24, 66] (win p32_11 0 36) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=17) (m:=19) block3211_11_0_17 block3211_11Join_17_36 (by decide +kernel)
theorem head3211_11 : [[5, 24, 66]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_11) (n:=36) (by decide +kernel) block3211_11Join_0_36) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_11Unit : (win reps3 11 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 11 1 = [[5, 24, 66]] by decide +kernel]
  exact head3211_11
theorem block3211_12_0_16 : part kit data 2 1 1 [5, 24, 96] (win p32_12 0 16) 339260948391378633769921840332087251157018214399 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_12_16_32 : part kit data 2 1 1 [5, 24, 96] (win p32_12 16 16) 1461456295204466563932204325504964553316614798319 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_12_32_35 : part kit data 2 1 1 [5, 24, 96] (win p32_12 32 3) 740967353430894533370435290180143599555869248503 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_12Join_16_35 : part kit data 2 1 1 [5, 24, 96] (win p32_12 16 19) 1461500896695029778678153941505218775849021471743 = true :=
  splitPart (i:=16) (n:=16) (m:=3) block3211_12_16_32 block3211_12_32_35 (by decide +kernel)
theorem block3211_12Join_0_35 : part kit data 2 1 1 [5, 24, 96] (win p32_12 0 35) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=16) (m:=19) block3211_12_0_16 block3211_12Join_16_35 (by decide +kernel)
theorem head3211_12 : [[5, 24, 96]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_12) (n:=35) (by decide +kernel) block3211_12Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_12Unit : (win reps3 12 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 12 1 = [[5, 24, 96]] by decide +kernel]
  exact head3211_12
theorem block3211_13_0_16 : part kit data 2 1 1 [5, 34, 72] (win p32_13 0 16) 1366633557342166907242889806843618738762992809983 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_13_16_32 : part kit data 2 1 1 [5, 34, 72] (win p32_13 16 16) 1442946850683802936116755508389594353306553016319 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_13Join_0_32 : part kit data 2 1 1 [5, 34, 72] (win p32_13 0 32) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=16) (m:=16) block3211_13_0_16 block3211_13_16_32 (by decide +kernel)
theorem head3211_13 : [[5, 34, 72]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_13) (n:=32) (by decide +kernel) block3211_13Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_13Unit : (win reps3 13 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 13 1 = [[5, 34, 72]] by decide +kernel]
  exact head3211_13
theorem block3211_14_0_17 : part kit data 2 1 1 [5, 34, 136] (win p32_14 0 17) 681814249314794649899493357373373556651315429375 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_14_17_31 : part kit data 2 1 1 [5, 34, 136] (win p32_14 17 14) 1334364864832521009055469781330015732610555967487 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_14Join_0_31 : part kit data 2 1 1 [5, 34, 136] (win p32_14 0 31) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=17) (m:=14) block3211_14_0_17 block3211_14_17_31 (by decide +kernel)
theorem head3211_14 : [[5, 34, 136]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_14) (n:=31) (by decide +kernel) block3211_14Join_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_14Unit : (win reps3 14 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 14 1 = [[5, 34, 136]] by decide +kernel]
  exact head3211_14

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_15_0_17 : part kit data 2 1 1 [5, 34, 384] (win p32_15 0 17) 1220289067597288474942573097329130140785837078527 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_15_17_31 : part kit data 2 1 1 [5, 34, 384] (win p32_15 17 14) 247069595586240488575288950244630589152230734847 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_15Join_0_31 : part kit data 2 1 1 [5, 34, 384] (win p32_15 0 31) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=17) (m:=14) block3211_15_0_17 block3211_15_17_31 (by decide +kernel)
theorem head3211_15 : [[5, 34, 384]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_15) (n:=31) (by decide +kernel) block3211_15Join_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_15Unit : (win reps3 15 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 15 1 = [[5, 34, 384]] by decide +kernel]
  exact head3211_15
theorem block3211_16_0_17 : part kit data 2 1 1 [5, 66, 136] (win p32_16 0 17) 1343017047632471080840773125962130480749447479295 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_16_17_34 : part kit data 2 1 1 [5, 66, 136] (win p32_16 17 17) 723918426455481085077945372362662773326824341487 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_16Join_0_34 : part kit data 2 1 1 [5, 66, 136] (win p32_16 0 34) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=17) (m:=17) block3211_16_0_17 block3211_16_17_34 (by decide +kernel)
theorem head3211_16 : [[5, 66, 136]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_16) (n:=34) (by decide +kernel) block3211_16Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_16Unit : (win reps3 16 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 16 1 = [[5, 66, 136]] by decide +kernel]
  exact head3211_16
theorem block3211_17_0_17 : part kit data 2 1 1 [5, 66, 384] (win p32_17 0 17) 911926182141744832764825531277093653496546983935 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_17_17_34 : part kit data 2 1 1 [5, 66, 384] (win p32_17 17 17) 613356895881569286780053781863145889469963436031 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_17Join_0_34 : part kit data 2 1 1 [5, 66, 384] (win p32_17 0 34) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=17) (m:=17) block3211_17_0_17 block3211_17_17_34 (by decide +kernel)
theorem head3211_17 : [[5, 66, 384]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_17) (n:=34) (by decide +kernel) block3211_17Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_17Unit : (win reps3 17 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 17 1 = [[5, 66, 384]] by decide +kernel]
  exact head3211_17
theorem block3211_18_0_18 : part kit data 2 1 1 [5, 72, 384] (win p32_18 0 18) 1437237031487501590006799378180056179594510467063 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_18_18_28 : part kit data 2 1 1 [5, 72, 384] (win p32_18 18 10) 70107495318032721286934067893657685339945131935 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_18Join_0_28 : part kit data 2 1 1 [5, 72, 384] (win p32_18 0 28) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=10) block3211_18_0_18 block3211_18_18_28 (by decide +kernel)
theorem head3211_18 : [[5, 72, 384]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_18) (n:=28) (by decide +kernel) block3211_18Join_0_28) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_18Unit : (win reps3 18 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 18 1 = [[5, 72, 384]] by decide +kernel]
  exact head3211_18
theorem block3211_19_0_17 : part kit data 2 1 1 [5, 96, 384] (win p32_19 0 17) 453839665452486006410004080854629741292406439935 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_19_17_34 : part kit data 2 1 1 [5, 96, 384] (win p32_19 17 17) 1014371384645544558504878108121404841044769505279 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_19Join_0_34 : part kit data 2 1 1 [5, 96, 384] (win p32_19 0 34) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=17) (m:=17) block3211_19_0_17 block3211_19_17_34 (by decide +kernel)
theorem head3211_19 : [[5, 96, 384]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_19) (n:=34) (by decide +kernel) block3211_19Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_19Unit : (win reps3 19 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 19 1 = [[5, 96, 384]] by decide +kernel]
  exact head3211_19

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_20_0_16 : part kit data 2 1 1 [12, 17, 34] (win p32_20 0 16) 1347028774598776386397512371450813657123683041279 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_20_16_29 : part kit data 2 1 1 [12, 17, 34] (win p32_20 16 13) 303289262548324141051146174746202289629342626799 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_20Join_0_29 : part kit data 2 1 1 [12, 17, 34] (win p32_20 0 29) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=16) (m:=13) block3211_20_0_16 block3211_20_16_29 (by decide +kernel)
theorem head3211_20 : [[12, 17, 34]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_20) (n:=29) (by decide +kernel) block3211_20Join_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_20Unit : (win reps3 20 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 20 1 = [[12, 17, 34]] by decide +kernel]
  exact head3211_20
theorem block3211_21_0_18 : part kit data 2 1 1 [12, 17, 96] (win p32_21 0 18) 730744518592638391238900066980325969170844876799 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_21_18_27 : part kit data 2 1 1 [12, 17, 96] (win p32_21 18 9) 921175443192676168631225803020251181233416266239 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_21Join_0_27 : part kit data 2 1 1 [12, 17, 96] (win p32_21 0 27) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=9) block3211_21_0_18 block3211_21_18_27 (by decide +kernel)
theorem head3211_21 : [[12, 17, 96]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_21) (n:=27) (by decide +kernel) block3211_21Join_0_27) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_21Unit : (win reps3 21 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 21 1 = [[12, 17, 96]] by decide +kernel]
  exact head3211_21
theorem block3211_22_0_16 : part kit data 2 1 1 [12, 33, 66] (win p32_22 0 16) 717476268349939185153031893843997017465540247485 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_22_16_33 : part kit data 2 1 1 [12, 33, 66] (win p32_22 16 17) 1406269572653200221297390821787085909828365165567 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_22Join_0_33 : part kit data 2 1 1 [12, 33, 66] (win p32_22 0 33) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=16) (m:=17) block3211_22_0_16 block3211_22_16_33 (by decide +kernel)
theorem head3211_22 : [[12, 33, 66]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_22) (n:=33) (by decide +kernel) block3211_22Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_22Unit : (win reps3 22 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 22 1 = [[12, 33, 66]] by decide +kernel]
  exact head3211_22
theorem block3211_23_0_16 : part kit data 2 1 1 [12, 33, 130] (win p32_23 0 16) 1182104441532109291206079746191534998972425764863 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_23_16_33 : part kit data 2 1 1 [12, 33, 130] (win p32_23 16 17) 1090253749157209237632018427176366970194981009407 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_23_33_34 : part kit data 2 1 1 [12, 33, 130] (win p32_23 33 1) 45687301485058818506980267831929389490206933013 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_23Join_16_34 : part kit data 2 1 1 [12, 33, 130] (win p32_23 16 18) 1090255186509927436194641754897507602733968898047 = true :=
  splitPart (i:=16) (n:=17) (m:=1) block3211_23_16_33 block3211_23_33_34 (by decide +kernel)
theorem block3211_23Join_0_34 : part kit data 2 1 1 [12, 33, 130] (win p32_23 0 34) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=16) (m:=18) block3211_23_0_16 block3211_23Join_16_34 (by decide +kernel)
theorem head3211_23 : [[12, 33, 130]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_23) (n:=34) (by decide +kernel) block3211_23Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_23Unit : (win reps3 23 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 23 1 = [[12, 33, 130]] by decide +kernel]
  exact head3211_23
theorem block3211_24_0_16 : part kit data 2 1 1 [12, 33, 258] (win p32_24 0 16) 730170780652139598113273127235878039477863544823 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_24_16_30 : part kit data 2 1 1 [12, 33, 258] (win p32_24 16 14) 1183879536374620758110812661800750204223009823743 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_24Join_0_30 : part kit data 2 1 1 [12, 33, 258] (win p32_24 0 30) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=16) (m:=14) block3211_24_0_16 block3211_24_16_30 (by decide +kernel)
theorem head3211_24 : [[12, 33, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_24) (n:=30) (by decide +kernel) block3211_24Join_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_24Unit : (win reps3 24 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 24 1 = [[12, 33, 258]] by decide +kernel]
  exact head3211_24

end EFL13M33Three.QuadNine.OddFour.Tables.Y7
