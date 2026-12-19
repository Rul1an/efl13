module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY8G10
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY8G27
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY8G18
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY8End
@[expose] public section
set_option Elab.async false

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_50_0_18 : part kit data 2 1 1 [18, 36, 72] (win p32_50 0 18) 644491228546675343109092934161989018865769594879 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_50_18_30 : part kit data 2 1 1 [18, 36, 72] (win p32_50 18 12) 1186730984815890592270915941391646829723600280680 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_50Join_0_30 : part kit data 2 1 1 [18, 36, 72] (win p32_50 0 30) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=12) block3211_50_0_18 block3211_50_18_30 (by decide +kernel)
theorem head3211_50 : [[18, 36, 72]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_50) (n:=30) (by decide +kernel) block3211_50Join_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_50Unit : (win reps3 50 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 50 1 = [[18, 36, 72]] by decide +kernel]
  exact head3211_50
theorem block3211_51_0_19 : part kit data 2 1 1 [18, 36, 129] (win p32_51 0 19) 361569864193807406429975274092880283814248579071 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_51_19_29 : part kit data 2 1 1 [18, 36, 129] (win p32_51 19 10) 1316968378633862544992309831227892587398937012928 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_51Join_0_29 : part kit data 2 1 1 [18, 36, 129] (win p32_51 0 29) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=19) (m:=10) block3211_51_0_19 block3211_51_19_29 (by decide +kernel)
theorem head3211_51 : [[18, 36, 129]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_51) (n:=29) (by decide +kernel) block3211_51Join_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_51Unit : (win reps3 51 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 51 1 = [[18, 36, 129]] by decide +kernel]
  exact head3211_51
theorem block3211_52_0_18 : part kit data 2 1 1 [18, 36, 136] (win p32_52 0 18) 547422526828699372255728159657895206588478586878 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_52_18_26 : part kit data 2 1 1 [18, 36, 136] (win p32_52 18 8) 1374417053000677575080722151809656725281596985513 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_52Join_0_26 : part kit data 2 1 1 [18, 36, 136] (win p32_52 0 26) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=8) block3211_52_0_18 block3211_52_18_26 (by decide +kernel)
theorem head3211_52 : [[18, 36, 136]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_52) (n:=26) (by decide +kernel) block3211_52Join_0_26) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_52Unit : (win reps3 52 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 52 1 = [[18, 36, 136]] by decide +kernel]
  exact head3211_52
theorem block3211_53_0_19 : part kit data 2 1 1 [18, 36, 257] (win p32_53 0 19) 1432543681917179483661088097789798119670059761615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_53_19_26 : part kit data 2 1 1 [18, 36, 257] (win p32_53 19 7) 489965232673126480038598524247234805423610486012 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_53Join_0_26 : part kit data 2 1 1 [18, 36, 257] (win p32_53 0 26) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=19) (m:=7) block3211_53_0_19 block3211_53_19_26 (by decide +kernel)
theorem head3211_53 : [[18, 36, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_53) (n:=26) (by decide +kernel) block3211_53Join_0_26) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_53Unit : (win reps3 53 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 53 1 = [[18, 36, 257]] by decide +kernel]
  exact head3211_53
theorem block3211_54_0_18 : part kit data 2 1 1 [18, 65, 132] (win p32_54 0 18) 672058343738131831935063390474482768176179314559 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_54_18_33 : part kit data 2 1 1 [18, 65, 132] (win p32_54 18 15) 1154818975220196247763534291771183132293461957099 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_54Join_0_33 : part kit data 2 1 1 [18, 65, 132] (win p32_54 0 33) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=15) block3211_54_0_18 block3211_54_18_33 (by decide +kernel)
theorem head3211_54 : [[18, 65, 132]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_54) (n:=33) (by decide +kernel) block3211_54Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_54Unit : (win reps3 54 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 54 1 = [[18, 65, 132]] by decide +kernel]
  exact head3211_54

end EFL13M33Three.QuadNine.OddFour.Tables.Y8

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_55_0_19 : part kit data 2 1 1 [18, 68, 129] (win p32_55 0 19) 1228146610968325854859423579403790921328435887990 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_55_19_28 : part kit data 2 1 1 [18, 68, 129] (win p32_55 19 9) 1341083043309276752813732519700325458580644686509 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_55Join_0_28 : part kit data 2 1 1 [18, 68, 129] (win p32_55 0 28) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=19) (m:=9) block3211_55_0_19 block3211_55_19_28 (by decide +kernel)
theorem head3211_55 : [[18, 68, 129]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_55) (n:=28) (by decide +kernel) block3211_55Join_0_28) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_55Unit : (win reps3 55 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 55 1 = [[18, 68, 129]] by decide +kernel]
  exact head3211_55
theorem block3211_56_0_18 : part kit data 2 1 1 [18, 68, 136] (win p32_56 0 18) 546546575492187949923410385897587143423020711910 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_56_18_28 : part kit data 2 1 1 [18, 68, 136] (win p32_56 18 10) 1018993470884653193054121488619366591193765835675 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_56Join_0_28 : part kit data 2 1 1 [18, 68, 136] (win p32_56 0 28) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=10) block3211_56_0_18 block3211_56_18_28 (by decide +kernel)
theorem head3211_56 : [[18, 68, 136]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_56) (n:=28) (by decide +kernel) block3211_56Join_0_28) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_56Unit : (win reps3 56 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 56 1 = [[18, 68, 136]] by decide +kernel]
  exact head3211_56
theorem block3211_57_0_20 : part kit data 2 1 1 [18, 68, 257] (win p32_57 0 20) 1409579926641848875804675514351710798754917384191 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_57_20_26 : part kit data 2 1 1 [18, 68, 257] (win p32_57 20 6) 1173740673379293868515678570638803785060628572614 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_57Join_0_26 : part kit data 2 1 1 [18, 68, 257] (win p32_57 0 26) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=20) (m:=6) block3211_57_0_20 block3211_57_20_26 (by decide +kernel)
theorem head3211_57 : [[18, 68, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_57) (n:=26) (by decide +kernel) block3211_57Join_0_26) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_57Unit : (win reps3 57 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 57 1 = [[18, 68, 257]] by decide +kernel]
  exact head3211_57
theorem block3211_58_0_18 : part kit data 2 1 1 [18, 96, 129] (win p32_58 0 18) 1026174708293949299615004939375787521954715467773 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_58_18_31 : part kit data 2 1 1 [18, 96, 129] (win p32_58 18 13) 538763537788624929535650244613097545488569727903 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_58Join_0_31 : part kit data 2 1 1 [18, 96, 129] (win p32_58 0 31) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=13) block3211_58_0_18 block3211_58_18_31 (by decide +kernel)
theorem head3211_58 : [[18, 96, 129]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_58) (n:=31) (by decide +kernel) block3211_58Join_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_58Unit : (win reps3 58 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 58 1 = [[18, 96, 129]] by decide +kernel]
  exact head3211_58
theorem block3211_59_0_18 : part kit data 2 1 1 [18, 96, 132] (win p32_59 0 18) 1369996839492354253456454418695503947621287723007 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_59_18_34 : part kit data 2 1 1 [18, 96, 132] (win p32_59 18 16) 181082023948943778573275938281632607811569449349 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_59Join_0_34 : part kit data 2 1 1 [18, 96, 132] (win p32_59 0 34) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=16) block3211_59_0_18 block3211_59_18_34 (by decide +kernel)
theorem head3211_59 : [[18, 96, 132]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_59) (n:=34) (by decide +kernel) block3211_59Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_59Unit : (win reps3 59 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 59 1 = [[18, 96, 132]] by decide +kernel]
  exact head3211_59

end EFL13M33Three.QuadNine.OddFour.Tables.Y8

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_60_0_19 : part kit data 2 1 1 [18, 96, 257] (win p32_60 0 19) 913427196671614373070538115662565041512686550975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_60_19_26 : part kit data 2 1 1 [18, 96, 257] (win p32_60 19 7) 667249647500566960399289613909095523132634978007 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_60Join_0_26 : part kit data 2 1 1 [18, 96, 257] (win p32_60 0 26) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=19) (m:=7) block3211_60_0_19 block3211_60_19_26 (by decide +kernel)
theorem head3211_60 : [[18, 96, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_60) (n:=26) (by decide +kernel) block3211_60Join_0_26) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_60Unit : (win reps3 60 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 60 1 = [[18, 96, 257]] by decide +kernel]
  exact head3211_60
theorem block3211_61_0_18 : part kit data 2 1 1 [18, 132, 257] (win p32_61 0 18) 1443454398494612478345196811997213843248872161023 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_61_18_27 : part kit data 2 1 1 [18, 132, 257] (win p32_61 18 9) 1231621760824393205190265707376842365705394190735 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_61Join_0_27 : part kit data 2 1 1 [18, 132, 257] (win p32_61 0 27) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=9) block3211_61_0_18 block3211_61_18_27 (by decide +kernel)
theorem head3211_61 : [[18, 132, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_61) (n:=27) (by decide +kernel) block3211_61Join_0_27) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_61Unit : (win reps3 61 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 61 1 = [[18, 132, 257]] by decide +kernel]
  exact head3211_61
theorem block3211_62_0_18 : part kit data 2 1 1 [20, 40, 65] (win p32_62 0 18) 1180155080650761450716968198610931359874453273599 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_62_18_25 : part kit data 2 1 1 [20, 40, 65] (win p32_62 18 7) 1388893012498857885328864715012174569148983410188 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_62Join_0_25 : part kit data 2 1 1 [20, 40, 65] (win p32_62 0 25) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=7) block3211_62_0_18 block3211_62_18_25 (by decide +kernel)
theorem head3211_62 : [[20, 40, 65]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_62) (n:=25) (by decide +kernel) block3211_62Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_62Unit : (win reps3 62 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 62 1 = [[20, 40, 65]] by decide +kernel]
  exact head3211_62
theorem block3211_63_0_18 : part kit data 2 1 1 [20, 40, 257] (win p32_63 0 18) 1278783225583639420352613125095231195128847663099 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_63_18_25 : part kit data 2 1 1 [20, 40, 257] (win p32_63 18 7) 1373981369680684897342699378198523385094956901901 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_63Join_0_25 : part kit data 2 1 1 [20, 40, 257] (win p32_63 0 25) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=7) block3211_63_0_18 block3211_63_18_25 (by decide +kernel)
theorem head3211_63 : [[20, 40, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_63) (n:=25) (by decide +kernel) block3211_63Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_63Unit : (win reps3 63 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 63 1 = [[20, 40, 257]] by decide +kernel]
  exact head3211_63
theorem block3211_64_0_19 : part kit data 2 1 1 [20, 40, 258] (win p32_64 0 19) 1368942392938087276870192445596054718287062236847 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_64_19_29 : part kit data 2 1 1 [20, 40, 258] (win p32_64 19 10) 683621435218133955036755363877787791443466386395 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_64Join_0_29 : part kit data 2 1 1 [20, 40, 258] (win p32_64 0 29) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=19) (m:=10) block3211_64_0_19 block3211_64_19_29 (by decide +kernel)
theorem head3211_64 : [[20, 40, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_64) (n:=29) (by decide +kernel) block3211_64Join_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_64Unit : (win reps3 64 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 64 1 = [[20, 40, 258]] by decide +kernel]
  exact head3211_64

end EFL13M33Three.QuadNine.OddFour.Tables.Y8

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_65_0_19 : part kit data 2 1 1 [20, 65, 136] (win p32_65 0 19) 1461267479418589258374074750526187517077566226127 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_65_19_24 : part kit data 2 1 1 [20, 65, 136] (win p32_65 19 5) 656768212297239609262124763707135600740023794544 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_65Join_0_24 : part kit data 2 1 1 [20, 65, 136] (win p32_65 0 24) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=19) (m:=5) block3211_65_0_19 block3211_65_19_24 (by decide +kernel)
theorem head3211_65 : [[20, 65, 136]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_65) (n:=24) (by decide +kernel) block3211_65Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_65Unit : (win reps3 65 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 65 1 = [[20, 65, 136]] by decide +kernel]
  exact head3211_65
theorem block3211_66_0_20 : part kit data 2 1 1 [20, 65, 258] (win p32_66 0 20) 1461456337580964320064594018493387770585099009531 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_66_20_23 : part kit data 2 1 1 [20, 65, 258] (win p32_66 20 3) 924928420298217537192725442557902888273254581791 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_66Join_0_23 : part kit data 2 1 1 [20, 65, 258] (win p32_66 0 23) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=20) (m:=3) block3211_66_0_20 block3211_66_20_23 (by decide +kernel)
theorem head3211_66 : [[20, 65, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_66) (n:=23) (by decide +kernel) block3211_66Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_66Unit : (win reps3 66 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 66 1 = [[20, 65, 258]] by decide +kernel]
  exact head3211_66
theorem block3211_67_0_18 : part kit data 2 1 1 [20, 72, 129] (win p32_67 0 18) 124232528851242278218970476492764582274619916287 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_67_18_33 : part kit data 2 1 1 [20, 72, 129] (win p32_67 18 15) 1337330453778113663669181117395252904861733092067 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_67Join_0_33 : part kit data 2 1 1 [20, 72, 129] (win p32_67 0 33) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=15) block3211_67_0_18 block3211_67_18_33 (by decide +kernel)
theorem head3211_67 : [[20, 72, 129]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_67) (n:=33) (by decide +kernel) block3211_67Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_67Unit : (win reps3 67 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 67 1 = [[20, 72, 129]] by decide +kernel]
  exact head3211_67
theorem block3211_68_0_18 : part kit data 2 1 1 [20, 72, 257] (win p32_68 0 18) 547170997053263414033803912868166564808887238655 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_68_18_27 : part kit data 2 1 1 [20, 72, 257] (win p32_68 18 9) 1396906306908669771753542759272679551428834620483 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_68Join_0_27 : part kit data 2 1 1 [20, 72, 257] (win p32_68 0 27) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=9) block3211_68_0_18 block3211_68_18_27 (by decide +kernel)
theorem head3211_68 : [[20, 72, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_68) (n:=27) (by decide +kernel) block3211_68Join_0_27) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_68Unit : (win reps3 68 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 68 1 = [[20, 72, 257]] by decide +kernel]
  exact head3211_68
theorem block3211_69_0_18 : part kit data 2 1 1 [20, 72, 258] (win p32_69 0 18) 661881021410948710227891388926619856397600817151 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_69_18_32 : part kit data 2 1 1 [20, 72, 258] (win p32_69 18 14) 1276672700994681928008696938005676118965110159851 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_69Join_0_32 : part kit data 2 1 1 [20, 72, 258] (win p32_69 0 32) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=14) block3211_69_0_18 block3211_69_18_32 (by decide +kernel)
theorem head3211_69 : [[20, 72, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_69) (n:=32) (by decide +kernel) block3211_69Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_69Unit : (win reps3 69 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 69 1 = [[20, 72, 258]] by decide +kernel]
  exact head3211_69

end EFL13M33Three.QuadNine.OddFour.Tables.Y8

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_70_0_18 : part kit data 2 1 1 [20, 96, 129] (win p32_70 0 18) 843480348493623174576144463043996010076161179135 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_70_18_29 : part kit data 2 1 1 [20, 96, 129] (win p32_70 18 11) 638945227463066279664295502663026316302812692399 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_70Join_0_29 : part kit data 2 1 1 [20, 96, 129] (win p32_70 0 29) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=11) block3211_70_0_18 block3211_70_18_29 (by decide +kernel)
theorem head3211_70 : [[20, 96, 129]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_70) (n:=29) (by decide +kernel) block3211_70Join_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_70Unit : (win reps3 70 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 70 1 = [[20, 96, 129]] by decide +kernel]
  exact head3211_70
theorem block3211_71_0_18 : part kit data 2 1 1 [20, 96, 136] (win p32_71 0 18) 706372400408337371206927424591390768521612882895 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_71_18_29 : part kit data 2 1 1 [20, 96, 136] (win p32_71 18 11) 1324467724630741918016757855519307658872131280569 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_71Join_0_29 : part kit data 2 1 1 [20, 96, 136] (win p32_71 0 29) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=11) block3211_71_0_18 block3211_71_18_29 (by decide +kernel)
theorem head3211_71 : [[20, 96, 136]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_71) (n:=29) (by decide +kernel) block3211_71Join_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_71Unit : (win reps3 71 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 71 1 = [[20, 96, 136]] by decide +kernel]
  exact head3211_71
theorem block3211_72_0_19 : part kit data 2 1 1 [20, 96, 257] (win p32_72 0 19) 1255975530429260641921246766105629384948179763199 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_72_19_24 : part kit data 2 1 1 [20, 96, 257] (win p32_72 19 5) 666883923601774977309773810101961398669959818498 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_72Join_0_24 : part kit data 2 1 1 [20, 96, 257] (win p32_72 0 24) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=19) (m:=5) block3211_72_0_19 block3211_72_19_24 (by decide +kernel)
theorem head3211_72 : [[20, 96, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_72) (n:=24) (by decide +kernel) block3211_72Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_72Unit : (win reps3 72 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 72 1 = [[20, 96, 257]] by decide +kernel]
  exact head3211_72
theorem block3211_73_0_20 : part kit data 2 1 1 [20, 96, 258] (win p32_73 0 20) 1346964661541439991009953044641537017024004222975 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_73_20_26 : part kit data 2 1 1 [20, 96, 258] (win p32_73 20 6) 718498600909844006172787891219547231896283248770 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_73Join_0_26 : part kit data 2 1 1 [20, 96, 258] (win p32_73 0 26) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=20) (m:=6) block3211_73_0_20 block3211_73_20_26 (by decide +kernel)
theorem head3211_73 : [[20, 96, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_73) (n:=26) (by decide +kernel) block3211_73Join_0_26) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_73Unit : (win reps3 73 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 73 1 = [[20, 96, 258]] by decide +kernel]
  exact head3211_73
theorem block3211_74_0_18 : part kit data 2 1 1 [20, 129, 258] (win p32_74 0 18) 1186707323709424539031580670210803951831233330687 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_74_18_28 : part kit data 2 1 1 [20, 129, 258] (win p32_74 18 10) 654538004714653003375669020981142451543454972435 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_74Join_0_28 : part kit data 2 1 1 [20, 129, 258] (win p32_74 0 28) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=10) block3211_74_0_18 block3211_74_18_28 (by decide +kernel)
theorem head3211_74 : [[20, 129, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_74) (n:=28) (by decide +kernel) block3211_74Join_0_28) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_74Unit : (win reps3 74 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 74 1 = [[20, 129, 258]] by decide +kernel]
  exact head3211_74

end EFL13M33Three.QuadNine.OddFour.Tables.Y8

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_75_0_19 : part kit data 2 1 1 [20, 136, 257] (win p32_75 0 19) 1397186288172353213466088238554187318589991812991 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_75_19_25 : part kit data 2 1 1 [20, 136, 257] (win p32_75 19 6) 706940971591190237522884731437937060963597382080 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_75Join_0_25 : part kit data 2 1 1 [20, 136, 257] (win p32_75 0 25) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=19) (m:=6) block3211_75_0_19 block3211_75_19_25 (by decide +kernel)
theorem head3211_75 : [[20, 136, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_75) (n:=25) (by decide +kernel) block3211_75Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_75Unit : (win reps3 75 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 75 1 = [[20, 136, 257]] by decide +kernel]
  exact head3211_75
theorem block3211_76_0_19 : part kit data 2 1 1 [20, 136, 258] (win p32_76 0 19) 1415813670848365077084401871328982206571603820511 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_76_19_25 : part kit data 2 1 1 [20, 136, 258] (win p32_76 19 6) 1418767656834818095622797034093600747079653222448 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_76Join_0_25 : part kit data 2 1 1 [20, 136, 258] (win p32_76 0 25) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=19) (m:=6) block3211_76_0_19 block3211_76_19_25 (by decide +kernel)
theorem head3211_76 : [[20, 136, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_76) (n:=25) (by decide +kernel) block3211_76Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_76Unit : (win reps3 76 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 76 1 = [[20, 136, 258]] by decide +kernel]
  exact head3211_76
theorem block3211_77_0_19 : part kit data 2 1 1 [48, 65, 132] (win p32_77 0 19) 582290701457597900339336102556507387800615648767 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_77_19_31 : part kit data 2 1 1 [48, 65, 132] (win p32_77 19 12) 1267478073508094334819248403689208414900495424373 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_77Join_0_31 : part kit data 2 1 1 [48, 65, 132] (win p32_77 0 31) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=19) (m:=12) block3211_77_0_19 block3211_77_19_31 (by decide +kernel)
theorem head3211_77 : [[48, 65, 132]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_77) (n:=31) (by decide +kernel) block3211_77Join_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_77Unit : (win reps3 77 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 77 1 = [[48, 65, 132]] by decide +kernel]
  exact head3211_77
theorem block3211_78_0_19 : part kit data 2 1 1 [48, 65, 258] (win p32_78 0 19) 637617330849496495261778685871233003724776406491 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_78_19_30 : part kit data 2 1 1 [48, 65, 258] (win p32_78 19 11) 1429174089331137900809958676778091417321869086439 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_78Join_0_30 : part kit data 2 1 1 [48, 65, 258] (win p32_78 0 30) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=19) (m:=11) block3211_78_0_19 block3211_78_19_30 (by decide +kernel)
theorem head3211_78 : [[48, 65, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_78) (n:=30) (by decide +kernel) block3211_78Join_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_78Unit : (win reps3 78 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 78 1 = [[48, 65, 258]] by decide +kernel]
  exact head3211_78
theorem block3211_79_0_19 : part kit data 2 1 1 [48, 68, 136] (win p32_79 0 19) 1438431512844575069698243295070849420986637352959 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_79_19_29 : part kit data 2 1 1 [48, 68, 136] (win p32_79 19 10) 117716410855385995428555099136564859606880464819 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_79Join_0_29 : part kit data 2 1 1 [48, 68, 136] (win p32_79 0 29) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=19) (m:=10) block3211_79_0_19 block3211_79_19_29 (by decide +kernel)
theorem head3211_79 : [[48, 68, 136]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_79) (n:=29) (by decide +kernel) block3211_79Join_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_79Unit : (win reps3 79 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 79 1 = [[48, 68, 136]] by decide +kernel]
  exact head3211_79

end EFL13M33Three.QuadNine.OddFour.Tables.Y8

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_80_0_20 : part kit data 2 1 1 [48, 68, 257] (win p32_80 0 20) 1453459300425253914592666430584100453539882467327 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_80_20_24 : part kit data 2 1 1 [48, 68, 257] (win p32_80 20 4) 1218372785533180693410237697041540790663207978146 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_80Join_0_24 : part kit data 2 1 1 [48, 68, 257] (win p32_80 0 24) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=20) (m:=4) block3211_80_0_20 block3211_80_20_24 (by decide +kernel)
theorem head3211_80 : [[48, 68, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_80) (n:=24) (by decide +kernel) block3211_80Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_80Unit : (win reps3 80 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 80 1 = [[48, 68, 257]] by decide +kernel]
  exact head3211_80
theorem block3211_81_0_19 : part kit data 2 1 1 [48, 68, 258] (win p32_81 0 19) 1370000928437865272192332360928643355758481629183 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_81_19_26 : part kit data 2 1 1 [48, 68, 258] (win p32_81 19 7) 331288348007607678379837956348194680382334689601 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_81Join_0_26 : part kit data 2 1 1 [48, 68, 258] (win p32_81 0 26) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=19) (m:=7) block3211_81_0_19 block3211_81_19_26 (by decide +kernel)
theorem head3211_81 : [[48, 68, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_81) (n:=26) (by decide +kernel) block3211_81Join_0_26) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_81Unit : (win reps3 81 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 81 1 = [[48, 68, 258]] by decide +kernel]
  exact head3211_81
theorem block3211_82_0_18 : part kit data 2 1 1 [65, 132, 258] (win p32_82 0 18) 248268792599850467630820913015190217456495886335 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_82_18_29 : part kit data 2 1 1 [65, 132, 258] (win p32_82 18 11) 1448383217751018164740002874219159426320843126817 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_82Join_0_29 : part kit data 2 1 1 [65, 132, 258] (win p32_82 0 29) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=11) block3211_82_0_18 block3211_82_18_29 (by decide +kernel)
theorem head3211_82 : [[65, 132, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_82) (n:=29) (by decide +kernel) block3211_82Join_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_82Unit : (win reps3 82 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 82 1 = [[65, 132, 258]] by decide +kernel]
  exact head3211_82
theorem block3211_83_0_18 : part kit data 2 1 1 [65, 144, 258] (win p32_83 0 18) 993314214033099129443553471478512670171881013183 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_83_18_27 : part kit data 2 1 1 [65, 144, 258] (win p32_83 18 9) 1384507784880807955051879169522887186484475591759 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_83Join_0_27 : part kit data 2 1 1 [65, 144, 258] (win p32_83 0 27) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=9) block3211_83_0_18 block3211_83_18_27 (by decide +kernel)
theorem head3211_83 : [[65, 144, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_83) (n:=27) (by decide +kernel) block3211_83Join_0_27) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_83Unit : (win reps3 83 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 83 1 = [[65, 144, 258]] by decide +kernel]
  exact head3211_83
theorem block3211_84_0_19 : part kit data 2 1 1 [68, 136, 257] (win p32_84 0 19) 1414390616200718828023072030548023918485892497387 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_84_19_26 : part kit data 2 1 1 [68, 136, 257] (win p32_84 19 7) 1431545819825479130578658544760220676335024039613 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_84Join_0_26 : part kit data 2 1 1 [68, 136, 257] (win p32_84 0 26) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=19) (m:=7) block3211_84_0_19 block3211_84_19_26 (by decide +kernel)
theorem head3211_84 : [[68, 136, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_84) (n:=26) (by decide +kernel) block3211_84Join_0_26) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_84Unit : (win reps3 84 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 84 1 = [[68, 136, 257]] by decide +kernel]
  exact head3211_84

end EFL13M33Three.QuadNine.OddFour.Tables.Y8

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_85_0_17 : part kit data 2 1 1 [68, 136, 258] (win p32_85 0 17) 1048162889018082204809575985109572084109188005599 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_85_17_33 : part kit data 2 1 1 [68, 136, 258] (win p32_85 17 16) 1429543928958450259802079957888263311611055958963 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_85Join_0_33 : part kit data 2 1 1 [68, 136, 258] (win p32_85 0 33) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=17) (m:=16) block3211_85_0_17 block3211_85_17_33 (by decide +kernel)
theorem head3211_85 : [[68, 136, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_85) (n:=33) (by decide +kernel) block3211_85Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_85Unit : (win reps3 85 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 85 1 = [[68, 136, 258]] by decide +kernel]
  exact head3211_85
theorem block3211_86_0_19 : part kit data 2 1 1 [68, 144, 257] (win p32_86 0 19) 1227154217618621882091485565087521203639176658943 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_86_19_29 : part kit data 2 1 1 [68, 144, 257] (win p32_86 19 10) 1437901785250866361460536096944726234804965602797 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_86Join_0_29 : part kit data 2 1 1 [68, 144, 257] (win p32_86 0 29) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=19) (m:=10) block3211_86_0_19 block3211_86_19_29 (by decide +kernel)
theorem head3211_86 : [[68, 144, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_86) (n:=29) (by decide +kernel) block3211_86Join_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_86Unit : (win reps3 86 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 86 1 = [[68, 144, 257]] by decide +kernel]
  exact head3211_86
theorem block3211_87_0_18 : part kit data 2 1 1 [68, 144, 258] (win p32_87 0 18) 1300835881116976921737559761973806258816865533183 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_87_18_30 : part kit data 2 1 1 [68, 144, 258] (win p32_87 18 12) 1272703528309897633244913032972111133077841870825 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_87Join_0_30 : part kit data 2 1 1 [68, 144, 258] (win p32_87 0 30) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=18) (m:=12) block3211_87_0_18 block3211_87_18_30 (by decide +kernel)
theorem head3211_87 : [[68, 144, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_87) (n:=30) (by decide +kernel) block3211_87Join_0_30) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_87Unit : (win reps3 87 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 87 1 = [[68, 144, 258]] by decide +kernel]
  exact head3211_87
theorem block3211_88_0_20 : part kit data 2 1 1 [96, 144, 257] (win p32_88 0 20) 1461501386712939680932506303046225331372836241407 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_88_20_24 : part kit data 2 1 1 [96, 144, 257] (win p32_88 20 4) 1215527461485643430696054932155254123821677102213 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_88Join_0_24 : part kit data 2 1 1 [96, 144, 257] (win p32_88 0 24) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=20) (m:=4) block3211_88_0_20 block3211_88_20_24 (by decide +kernel)
theorem head3211_88 : [[96, 144, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_88) (n:=24) (by decide +kernel) block3211_88Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_88Unit : (win reps3 88 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 88 1 = [[96, 144, 257]] by decide +kernel]
  exact head3211_88
theorem block3211_89_0_19 : part kit data 2 1 1 [96, 144, 258] (win p32_89 0 19) 1461493097603957032069952433442611722297181995007 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_89_19_25 : part kit data 2 1 1 [96, 144, 258] (win p32_89 19 6) 855598979873302281154051561329586254285467281291 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_89Join_0_25 : part kit data 2 1 1 [96, 144, 258] (win p32_89 0 25) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=19) (m:=6) block3211_89_0_19 block3211_89_19_25 (by decide +kernel)
theorem head3211_89 : [[96, 144, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_89) (n:=25) (by decide +kernel) block3211_89Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_89Unit : (win reps3 89 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 89 1 = [[96, 144, 258]] by decide +kernel]
  exact head3211_89

end EFL13M33Three.QuadNine.OddFour.Tables.Y8

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book3211Join_0_2 : (win reps3 0 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=1) (m:=1) head3211_0Unit head3211_1Unit
theorem book3211Join_3_5 : (win reps3 3 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=3) (n:=1) (m:=1) head3211_3Unit head3211_4Unit
theorem book3211Join_2_5 : (win reps3 2 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=2) (n:=1) (m:=2) head3211_2Unit book3211Join_3_5
theorem book3211Join_0_5 : (win reps3 0 5).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=2) (m:=3) book3211Join_0_2 book3211Join_2_5
theorem book3211Join_6_8 : (win reps3 6 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=6) (n:=1) (m:=1) head3211_6Unit head3211_7Unit
theorem book3211Join_5_8 : (win reps3 5 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=5) (n:=1) (m:=2) head3211_5Unit book3211Join_6_8
theorem book3211Join_9_11 : (win reps3 9 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=9) (n:=1) (m:=1) head3211_9Unit head3211_10Unit
theorem book3211Join_8_11 : (win reps3 8 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=8) (n:=1) (m:=2) head3211_8Unit book3211Join_9_11
theorem book3211Join_5_11 : (win reps3 5 6).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=5) (n:=3) (m:=3) book3211Join_5_8 book3211Join_8_11
theorem book3211Join_0_11 : (win reps3 0 11).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=5) (m:=6) book3211Join_0_5 book3211Join_5_11
theorem book3211Join_11_13 : (win reps3 11 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=11) (n:=1) (m:=1) head3211_11Unit head3211_12Unit
theorem book3211Join_14_16 : (win reps3 14 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=14) (n:=1) (m:=1) head3211_14Unit head3211_15Unit
theorem book3211Join_13_16 : (win reps3 13 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=13) (n:=1) (m:=2) head3211_13Unit book3211Join_14_16
theorem book3211Join_11_16 : (win reps3 11 5).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=11) (n:=2) (m:=3) book3211Join_11_13 book3211Join_13_16
theorem book3211Join_17_19 : (win reps3 17 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=17) (n:=1) (m:=1) head3211_17Unit head3211_18Unit
theorem book3211Join_16_19 : (win reps3 16 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=16) (n:=1) (m:=2) head3211_16Unit book3211Join_17_19
theorem book3211Join_20_22 : (win reps3 20 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=20) (n:=1) (m:=1) head3211_20Unit head3211_21Unit
theorem book3211Join_19_22 : (win reps3 19 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=19) (n:=1) (m:=2) head3211_19Unit book3211Join_20_22
theorem book3211Join_16_22 : (win reps3 16 6).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=16) (n:=3) (m:=3) book3211Join_16_19 book3211Join_19_22
theorem book3211Join_11_22 : (win reps3 11 11).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=11) (n:=5) (m:=6) book3211Join_11_16 book3211Join_16_22
theorem book3211Join_0_22 : (win reps3 0 22).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=11) (m:=11) book3211Join_0_11 book3211Join_11_22
theorem book3211Join_22_24 : (win reps3 22 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=22) (n:=1) (m:=1) head3211_22Unit head3211_23Unit
theorem book3211Join_25_27 : (win reps3 25 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=25) (n:=1) (m:=1) head3211_25Unit head3211_26Unit
theorem book3211Join_24_27 : (win reps3 24 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=24) (n:=1) (m:=2) head3211_24Unit book3211Join_25_27
theorem book3211Join_22_27 : (win reps3 22 5).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=22) (n:=2) (m:=3) book3211Join_22_24 book3211Join_24_27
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
theorem book3211Join_22_33 : (win reps3 22 11).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=22) (n:=5) (m:=6) book3211Join_22_27 book3211Join_27_33
theorem book3211Join_34_36 : (win reps3 34 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=34) (n:=1) (m:=1) head3211_34Unit head3211_35Unit
theorem book3211Join_33_36 : (win reps3 33 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=33) (n:=1) (m:=2) head3211_33Unit book3211Join_34_36
theorem book3211Join_37_39 : (win reps3 37 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=37) (n:=1) (m:=1) head3211_37Unit head3211_38Unit
theorem book3211Join_36_39 : (win reps3 36 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=36) (n:=1) (m:=2) head3211_36Unit book3211Join_37_39
theorem book3211Join_33_39 : (win reps3 33 6).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=33) (n:=3) (m:=3) book3211Join_33_36 book3211Join_36_39
theorem book3211Join_40_42 : (win reps3 40 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=40) (n:=1) (m:=1) head3211_40Unit head3211_41Unit
theorem book3211Join_39_42 : (win reps3 39 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=39) (n:=1) (m:=2) head3211_39Unit book3211Join_40_42
theorem book3211Join_43_45 : (win reps3 43 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=43) (n:=1) (m:=1) head3211_43Unit head3211_44Unit
theorem book3211Join_42_45 : (win reps3 42 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=42) (n:=1) (m:=2) head3211_42Unit book3211Join_43_45
theorem book3211Join_39_45 : (win reps3 39 6).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=39) (n:=3) (m:=3) book3211Join_39_42 book3211Join_42_45
theorem book3211Join_33_45 : (win reps3 33 12).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=33) (n:=6) (m:=6) book3211Join_33_39 book3211Join_39_45
theorem book3211Join_22_45 : (win reps3 22 23).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=22) (n:=11) (m:=12) book3211Join_22_33 book3211Join_33_45
theorem book3211Join_0_45 : (win reps3 0 45).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=22) (m:=23) book3211Join_0_22 book3211Join_22_45
theorem book3211Join_45_47 : (win reps3 45 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=45) (n:=1) (m:=1) head3211_45Unit head3211_46Unit
theorem book3211Join_48_50 : (win reps3 48 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=48) (n:=1) (m:=1) head3211_48Unit head3211_49Unit
theorem book3211Join_47_50 : (win reps3 47 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=47) (n:=1) (m:=2) head3211_47Unit book3211Join_48_50
theorem book3211Join_45_50 : (win reps3 45 5).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=45) (n:=2) (m:=3) book3211Join_45_47 book3211Join_47_50
theorem book3211Join_51_53 : (win reps3 51 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=51) (n:=1) (m:=1) head3211_51Unit head3211_52Unit
theorem book3211Join_50_53 : (win reps3 50 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=50) (n:=1) (m:=2) head3211_50Unit book3211Join_51_53
theorem book3211Join_54_56 : (win reps3 54 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=54) (n:=1) (m:=1) head3211_54Unit head3211_55Unit
theorem book3211Join_53_56 : (win reps3 53 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=53) (n:=1) (m:=2) head3211_53Unit book3211Join_54_56
theorem book3211Join_50_56 : (win reps3 50 6).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=50) (n:=3) (m:=3) book3211Join_50_53 book3211Join_53_56
theorem book3211Join_45_56 : (win reps3 45 11).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=45) (n:=5) (m:=6) book3211Join_45_50 book3211Join_50_56
theorem book3211Join_56_58 : (win reps3 56 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=56) (n:=1) (m:=1) head3211_56Unit head3211_57Unit
theorem book3211Join_59_61 : (win reps3 59 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=59) (n:=1) (m:=1) head3211_59Unit head3211_60Unit
theorem book3211Join_58_61 : (win reps3 58 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=58) (n:=1) (m:=2) head3211_58Unit book3211Join_59_61
theorem book3211Join_56_61 : (win reps3 56 5).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=56) (n:=2) (m:=3) book3211Join_56_58 book3211Join_58_61
theorem book3211Join_62_64 : (win reps3 62 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=62) (n:=1) (m:=1) head3211_62Unit head3211_63Unit
theorem book3211Join_61_64 : (win reps3 61 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=61) (n:=1) (m:=2) head3211_61Unit book3211Join_62_64
theorem book3211Join_65_67 : (win reps3 65 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=65) (n:=1) (m:=1) head3211_65Unit head3211_66Unit
theorem book3211Join_64_67 : (win reps3 64 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=64) (n:=1) (m:=2) head3211_64Unit book3211Join_65_67
theorem book3211Join_61_67 : (win reps3 61 6).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=61) (n:=3) (m:=3) book3211Join_61_64 book3211Join_64_67
theorem book3211Join_56_67 : (win reps3 56 11).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=56) (n:=5) (m:=6) book3211Join_56_61 book3211Join_61_67
theorem book3211Join_45_67 : (win reps3 45 22).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=45) (n:=11) (m:=11) book3211Join_45_56 book3211Join_56_67
theorem book3211Join_67_69 : (win reps3 67 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=67) (n:=1) (m:=1) head3211_67Unit head3211_68Unit
theorem book3211Join_70_72 : (win reps3 70 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=70) (n:=1) (m:=1) head3211_70Unit head3211_71Unit
theorem book3211Join_69_72 : (win reps3 69 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=69) (n:=1) (m:=2) head3211_69Unit book3211Join_70_72
theorem book3211Join_67_72 : (win reps3 67 5).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=67) (n:=2) (m:=3) book3211Join_67_69 book3211Join_69_72
theorem book3211Join_73_75 : (win reps3 73 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=73) (n:=1) (m:=1) head3211_73Unit head3211_74Unit
theorem book3211Join_72_75 : (win reps3 72 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=72) (n:=1) (m:=2) head3211_72Unit book3211Join_73_75
theorem book3211Join_76_78 : (win reps3 76 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=76) (n:=1) (m:=1) head3211_76Unit head3211_77Unit
theorem book3211Join_75_78 : (win reps3 75 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=75) (n:=1) (m:=2) head3211_75Unit book3211Join_76_78
theorem book3211Join_72_78 : (win reps3 72 6).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=72) (n:=3) (m:=3) book3211Join_72_75 book3211Join_75_78
theorem book3211Join_67_78 : (win reps3 67 11).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=67) (n:=5) (m:=6) book3211Join_67_72 book3211Join_72_78
theorem book3211Join_79_81 : (win reps3 79 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=79) (n:=1) (m:=1) head3211_79Unit head3211_80Unit
theorem book3211Join_78_81 : (win reps3 78 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=78) (n:=1) (m:=2) head3211_78Unit book3211Join_79_81
theorem book3211Join_82_84 : (win reps3 82 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=82) (n:=1) (m:=1) head3211_82Unit head3211_83Unit
theorem book3211Join_81_84 : (win reps3 81 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=81) (n:=1) (m:=2) head3211_81Unit book3211Join_82_84
theorem book3211Join_78_84 : (win reps3 78 6).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=78) (n:=3) (m:=3) book3211Join_78_81 book3211Join_81_84
theorem book3211Join_85_87 : (win reps3 85 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=85) (n:=1) (m:=1) head3211_85Unit head3211_86Unit
theorem book3211Join_84_87 : (win reps3 84 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=84) (n:=1) (m:=2) head3211_84Unit book3211Join_85_87
theorem book3211Join_88_90 : (win reps3 88 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=88) (n:=1) (m:=1) head3211_88Unit head3211_89Unit
theorem book3211Join_87_90 : (win reps3 87 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=87) (n:=1) (m:=2) head3211_87Unit book3211Join_88_90
theorem book3211Join_84_90 : (win reps3 84 6).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=84) (n:=3) (m:=3) book3211Join_84_87 book3211Join_87_90
theorem book3211Join_78_90 : (win reps3 78 12).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=78) (n:=6) (m:=6) book3211Join_78_84 book3211Join_84_90
theorem book3211Join_67_90 : (win reps3 67 23).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=67) (n:=11) (m:=12) book3211Join_67_78 book3211Join_78_90
theorem book3211Join_45_90 : (win reps3 45 45).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=45) (n:=22) (m:=23) book3211Join_45_67 book3211Join_67_90
theorem book3211Join_0_90 : (win reps3 0 90).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=45) (m:=45) book3211Join_0_45 book3211Join_45_90
theorem book3211 : (kit.heads 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  endAll (xs:=reps3) (n:=90) (by decide +kernel) book3211Join_0_90

end EFL13M33Three.QuadNine.OddFour.Tables.Y8
set_option Elab.async false

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_0_0_11 : part kit data 2 2 1 [3, 20] (win p22_0 0 11) 116094091440722383125010147691901574316198743929 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_0_11_24 : part kit data 2 2 1 [3, 20] (win p22_0 11 13) 1369693061538643695502607841009034173173587769039 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_0Join_0_24 : part kit data 2 2 1 [3, 20] (win p22_0 0 24) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=13) block2221_0_0_11 block2221_0_11_24 (by decide +kernel)
theorem head2221_0 : [[3, 20]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_0) (n:=24) (by decide +kernel) block2221_0Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_0Unit : (win reps2 0 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 0 1 = [[3, 20]] by decide +kernel]
  exact head2221_0
theorem block2221_1_0_12 : part kit data 2 2 1 [3, 48] (win p22_1 0 12) 151562980866101667143948213369766288917678585214 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_1_12_23 : part kit data 2 2 1 [3, 48] (win p22_1 12 11) 1312793157464872225017376524071880187051993145265 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_1Join_0_23 : part kit data 2 2 1 [3, 48] (win p22_1 0 23) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=12) (m:=11) block2221_1_0_12 block2221_1_12_23 (by decide +kernel)
theorem head2221_1 : [[3, 48]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_1) (n:=23) (by decide +kernel) block2221_1Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_1Unit : (win reps2 1 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 1 1 = [[3, 48]] by decide +kernel]
  exact head2221_1
theorem block2221_2_0_12 : part kit data 2 2 1 [3, 68] (win p22_2 0 12) 449769618170544423590737548586881397254872833530 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_2_12_24 : part kit data 2 2 1 [3, 68] (win p22_2 12 12) 920388512639610461660253565674902929628149442543 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_2_24_26 : part kit data 2 2 1 [3, 68] (win p22_2 24 2) 91344557483503209683125993339306003423695995952 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_2Join_12_26 : part kit data 2 2 1 [3, 68] (win p22_2 12 14) 1011733064593525206184372002249384084105117689855 = true :=
  splitPart (i:=12) (n:=12) (m:=2) block2221_2_12_24 block2221_2_24_26 (by decide +kernel)
theorem block2221_2Join_0_26 : part kit data 2 2 1 [3, 68] (win p22_2 0 26) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=12) (m:=14) block2221_2_0_12 block2221_2Join_12_26 (by decide +kernel)
theorem head2221_2 : [[3, 68]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_2) (n:=26) (by decide +kernel) block2221_2Join_0_26) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_2Unit : (win reps2 2 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 2 1 = [[3, 68]] by decide +kernel]
  exact head2221_2
theorem block2221_3_0_12 : part kit data 2 2 1 [3, 96] (win p22_3 0 12) 1027322550559112586083166240200530014043363080917 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_3_12_23 : part kit data 2 2 1 [3, 96] (win p22_3 12 11) 444169820623421661392421610467359154736386475947 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_3Join_0_23 : part kit data 2 2 1 [3, 96] (win p22_3 0 23) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=12) (m:=11) block2221_3_0_12 block2221_3_12_23 (by decide +kernel)
theorem head2221_3 : [[3, 96]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_3) (n:=23) (by decide +kernel) block2221_3Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_3Unit : (win reps2 3 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 3 1 = [[3, 96]] by decide +kernel]
  exact head2221_3
theorem block2221_4_0_11 : part kit data 2 2 1 [5, 10] (win p22_4 0 11) 525291260089628205332535399618373799440743612239 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_4_11_22 : part kit data 2 2 1 [5, 10] (win p22_4 11 11) 1300158691329456398586747089266289709596248754352 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_4_22_23 : part kit data 2 2 1 [5, 10] (win p22_4 22 1) 1605653654294204871142331872808242923401390080 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_4Join_11_23 : part kit data 2 2 1 [5, 10] (win p22_4 11 12) 1301585939022162358472757135392880736829508544688 = true :=
  splitPart (i:=11) (n:=11) (m:=1) block2221_4_11_22 block2221_4_22_23 (by decide +kernel)
theorem block2221_4Join_0_23 : part kit data 2 2 1 [5, 10] (win p22_4 0 23) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=12) block2221_4_0_11 block2221_4Join_11_23 (by decide +kernel)
theorem head2221_4 : [[5, 10]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_4) (n:=23) (by decide +kernel) block2221_4Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_4Unit : (win reps2 4 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 4 1 = [[5, 10]] by decide +kernel]
  exact head2221_4

end EFL13M33Three.QuadNine.OddFour.Tables.Y8

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_5_0_10 : part kit data 2 2 1 [5, 18] (win p22_5 0 10) 46636622468537528122786532442420016582479536070 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_5_10_21 : part kit data 2 2 1 [5, 18] (win p22_5 10 11) 1414865014862406928455766597858720615605243736121 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_5Join_0_21 : part kit data 2 2 1 [5, 18] (win p22_5 0 21) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=10) (m:=11) block2221_5_0_10 block2221_5_10_21 (by decide +kernel)
theorem head2221_5 : [[5, 18]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_5) (n:=21) (by decide +kernel) block2221_5Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_5Unit : (win reps2 5 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 5 1 = [[5, 18]] by decide +kernel]
  exact head2221_5
theorem block2221_6_0_11 : part kit data 2 2 1 [5, 24] (win p22_6 0 11) 274783488992439427322411434956654679233996388575 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6_11_22 : part kit data 2 2 1 [5, 24] (win p22_6 11 11) 1186718148343780402880202841677243118647644235680 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6Join_0_22 : part kit data 2 2 1 [5, 24] (win p22_6 0 22) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=11) block2221_6_0_11 block2221_6_11_22 (by decide +kernel)
theorem head2221_6 : [[5, 24]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_6) (n:=22) (by decide +kernel) block2221_6Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_6Unit : (win reps2 6 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 6 1 = [[5, 24]] by decide +kernel]
  exact head2221_6
theorem block2221_7_0_11 : part kit data 2 2 1 [5, 48] (win p22_7 0 11) 619929300938817820959623108126295708843921317606 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_7_11_21 : part kit data 2 2 1 [5, 48] (win p22_7 11 10) 1209847199386681524882734726258314848532083504639 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_7Join_0_21 : part kit data 2 2 1 [5, 48] (win p22_7 0 21) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=10) block2221_7_0_11 block2221_7_11_21 (by decide +kernel)
theorem head2221_7 : [[5, 48]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_7) (n:=21) (by decide +kernel) block2221_7Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_7Unit : (win reps2 7 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 7 1 = [[5, 48]] by decide +kernel]
  exact head2221_7
theorem block2221_8_0_12 : part kit data 2 2 1 [5, 72] (win p22_8 0 12) 38745743904208528944832443488555873178379083401 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_8_12_23 : part kit data 2 2 1 [5, 72] (win p22_8 12 11) 1422778199786557166701153298617392929603158242806 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_8Join_0_23 : part kit data 2 2 1 [5, 72] (win p22_8 0 23) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=12) (m:=11) block2221_8_0_12 block2221_8_12_23 (by decide +kernel)
theorem head2221_8 : [[5, 72]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_8) (n:=23) (by decide +kernel) block2221_8Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_8Unit : (win reps2 8 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 8 1 = [[5, 72]] by decide +kernel]
  exact head2221_8
theorem block2221_9_0_12 : part kit data 2 2 1 [5, 96] (win p22_9 0 12) 322585800040299133789066844669990638495642598795 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_9_12_23 : part kit data 2 2 1 [5, 96] (win p22_9 12 11) 1141770332676015704181697200516435311165215473396 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_9Join_0_23 : part kit data 2 2 1 [5, 96] (win p22_9 0 23) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=12) (m:=11) block2221_9_0_12 block2221_9_12_23 (by decide +kernel)
theorem head2221_9 : [[5, 96]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_9) (n:=23) (by decide +kernel) block2221_9Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_9Unit : (win reps2 9 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 9 1 = [[5, 96]] by decide +kernel]
  exact head2221_9

end EFL13M33Three.QuadNine.OddFour.Tables.Y8

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_10_0_11 : part kit data 2 2 1 [5, 258] (win p22_10 0 11) 931567054208078888907590009609367963554117573201 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_10_11_23 : part kit data 2 2 1 [5, 258] (win p22_10 11 12) 1277901582526059000188324380477952833063788459439 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_10_23_24 : part kit data 2 2 1 [5, 258] (win p22_10 23 1) 9903520314283042202483425280 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_10Join_11_24 : part kit data 2 2 1 [5, 258] (win p22_10 11 13) 1277901582526059000198227900792235875266269787567 = true :=
  splitPart (i:=11) (n:=12) (m:=1) block2221_10_11_23 block2221_10_23_24 (by decide +kernel)
theorem block2221_10Join_0_24 : part kit data 2 2 1 [5, 258] (win p22_10 0 24) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=13) block2221_10_0_11 block2221_10Join_11_24 (by decide +kernel)
theorem head2221_10 : [[5, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_10) (n:=24) (by decide +kernel) block2221_10Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_10Unit : (win reps2 10 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 10 1 = [[5, 258]] by decide +kernel]
  exact head2221_10
theorem block2221_11_0_11 : part kit data 2 2 1 [6, 17] (win p22_11 0 11) 37562012469391113369525078034452553748981498451 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_11_11_23 : part kit data 2 2 1 [6, 17] (win p22_11 11 12) 1379692152581665583004333386809640330979196779564 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_11_23_25 : part kit data 2 2 1 [6, 17] (win p22_11 23 2) 47101967665258144780895823928763108769644152192 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_11Join_11_25 : part kit data 2 2 1 [6, 17] (win p22_11 11 14) 1426794120246923727785229210737826961403269332396 = true :=
  splitPart (i:=11) (n:=12) (m:=2) block2221_11_11_23 block2221_11_23_25 (by decide +kernel)
theorem block2221_11Join_0_25 : part kit data 2 2 1 [6, 17] (win p22_11 0 25) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=14) block2221_11_0_11 block2221_11Join_11_25 (by decide +kernel)
theorem head2221_11 : [[6, 17]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_11) (n:=25) (by decide +kernel) block2221_11Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_11Unit : (win reps2 11 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 11 1 = [[6, 17]] by decide +kernel]
  exact head2221_11
theorem block2221_12_0_10 : part kit data 2 2 1 [6, 24] (win p22_12 0 10) 17317237164105707888561030916236877317723848072 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_12_10_22 : part kit data 2 2 1 [6, 24] (win p22_12 10 12) 1398508896927416240889037148421728814078062637655 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_12_22_25 : part kit data 2 2 1 [6, 24] (win p22_12 22 3) 45676200828908519705940243922621784008861745184 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_12Join_10_25 : part kit data 2 2 1 [6, 24] (win p22_12 10 15) 1444185097745690936628697460898210334272864072311 = true :=
  splitPart (i:=10) (n:=12) (m:=3) block2221_12_10_22 block2221_12_22_25 (by decide +kernel)
theorem block2221_12Join_0_25 : part kit data 2 2 1 [6, 24] (win p22_12 0 25) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=10) (m:=15) block2221_12_0_10 block2221_12Join_10_25 (by decide +kernel)
theorem head2221_12 : [[6, 24]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_12) (n:=25) (by decide +kernel) block2221_12Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_12Unit : (win reps2 12 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 12 1 = [[6, 24]] by decide +kernel]
  exact head2221_12
theorem block2221_13_0_11 : part kit data 2 2 1 [6, 48] (win p22_13 0 11) 3587026562081501222570255797281602009722857734 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_13_11_22 : part kit data 2 2 1 [6, 48] (win p22_13 11 11) 1446315438566165023915040321453903942850166388459 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_13_22_24 : part kit data 2 2 1 [6, 48] (win p22_13 22 2) 11599175182785560260822412446295738099454443664 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_13Join_11_24 : part kit data 2 2 1 [6, 48] (win p22_13 11 13) 1457914613663879992277268272691544311155503658747 = true :=
  splitPart (i:=11) (n:=11) (m:=2) block2221_13_11_22 block2221_13_22_24 (by decide +kernel)
theorem block2221_13Join_0_24 : part kit data 2 2 1 [6, 48] (win p22_13 0 24) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=13) block2221_13_0_11 block2221_13Join_11_24 (by decide +kernel)
theorem head2221_13 : [[6, 48]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_13) (n:=24) (by decide +kernel) block2221_13Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_13Unit : (win reps2 13 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 13 1 = [[6, 48]] by decide +kernel]
  exact head2221_13
theorem block2221_14_0_12 : part kit data 2 2 1 [6, 65] (win p22_14 0 12) 1036210727699169360791385921215469593692332037218 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_14_12_24 : part kit data 2 2 1 [6, 65] (win p22_14 12 12) 426182996652648866461331901776327042183458847260 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_14_24_27 : part kit data 2 2 1 [6, 65] (win p22_14 24 3) 1962476469164894858120642727232976959201608065 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_14Join_12_27 : part kit data 2 2 1 [6, 65] (win p22_14 12 15) 428145473121813761319447708800281560625689000861 = true :=
  splitPart (i:=12) (n:=12) (m:=3) block2221_14_12_24 block2221_14_24_27 (by decide +kernel)
theorem block2221_14Join_0_27 : part kit data 2 2 1 [6, 65] (win p22_14 0 27) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=12) (m:=15) block2221_14_0_12 block2221_14Join_12_27 (by decide +kernel)
theorem head2221_14 : [[6, 65]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_14) (n:=27) (by decide +kernel) block2221_14Join_0_27) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_14Unit : (win reps2 14 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 14 1 = [[6, 65]] by decide +kernel]
  exact head2221_14

end EFL13M33Three.QuadNine.OddFour.Tables.Y8

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_15_0_11 : part kit data 2 2 1 [6, 72] (win p22_15 0 11) 234431328412196162384431977883137054900369918222 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_15_11_22 : part kit data 2 2 1 [6, 72] (win p22_15 11 11) 1204227028306939401129225700036903736089803423440 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_15_22_26 : part kit data 2 2 1 [6, 72] (win p22_15 22 4) 114237313025819148006259737928365826664017526817 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_15Join_11_26 : part kit data 2 2 1 [6, 72] (win p22_15 11 15) 1227075887508494671999230399325411667842349137649 = true :=
  splitPart (i:=11) (n:=11) (m:=4) block2221_15_11_22 block2221_15_22_26 (by decide +kernel)
theorem block2221_15Join_0_26 : part kit data 2 2 1 [6, 72] (win p22_15 0 26) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=15) block2221_15_0_11 block2221_15Join_11_26 (by decide +kernel)
theorem head2221_15 : [[6, 72]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_15) (n:=26) (by decide +kernel) block2221_15Join_0_26) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_15Unit : (win reps2 15 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 15 1 = [[6, 72]] by decide +kernel]
  exact head2221_15
theorem block2221_16_0_10 : part kit data 2 2 1 [6, 96] (win p22_16 0 10) 11614692147648529701408263952591097143792632294 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_16_10_21 : part kit data 2 2 1 [6, 96] (win p22_16 10 11) 1124384825749550231033793574899329836665129516041 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_16_21_26 : part kit data 2 2 1 [6, 96] (win p22_16 21 5) 329427050588645548099558880251873838306152301200 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_16Join_10_26 : part kit data 2 2 1 [6, 96] (win p22_16 10 16) 1449886945183254389460442168712159133227244584601 = true :=
  splitPart (i:=10) (n:=11) (m:=5) block2221_16_10_21 block2221_16_21_26 (by decide +kernel)
theorem block2221_16Join_0_26 : part kit data 2 2 1 [6, 96] (win p22_16 0 26) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=10) (m:=16) block2221_16_0_10 block2221_16Join_10_26 (by decide +kernel)
theorem head2221_16 : [[6, 96]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_16) (n:=26) (by decide +kernel) block2221_16Join_0_26) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_16Unit : (win reps2 16 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 16 1 = [[6, 96]] by decide +kernel]
  exact head2221_16
theorem block2221_17_0_11 : part kit data 2 2 1 [6, 257] (win p22_17 0 11) 905294846098319023924544105119877944317142210816 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_17_11_23 : part kit data 2 2 1 [6, 257] (win p22_17 11 12) 1381153167471361137216670687580844795991212123821 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_17_23_26 : part kit data 2 2 1 [6, 257] (win p22_17 23 3) 91391249753667068791560722123553426317433110614 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_17Join_11_26 : part kit data 2 2 1 [6, 257] (win p22_17 11 15) 1381200561999425885605090028910432248403189524223 = true :=
  splitPart (i:=11) (n:=12) (m:=3) block2221_17_11_23 block2221_17_23_26 (by decide +kernel)
theorem block2221_17Join_0_26 : part kit data 2 2 1 [6, 257] (win p22_17 0 26) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=15) block2221_17_0_11 block2221_17Join_11_26 (by decide +kernel)
theorem head2221_17 : [[6, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_17) (n:=26) (by decide +kernel) block2221_17Join_0_26) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_17Unit : (win reps2 17 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 17 1 = [[6, 257]] by decide +kernel]
  exact head2221_17
theorem block2221_18_0_12 : part kit data 2 2 1 [17, 34] (win p22_18 0 12) 34654829373035376267189361978227472931201488250 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_18_12_22 : part kit data 2 2 1 [17, 34] (win p22_18 12 10) 1426848201759760700881071646279518394308948388485 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_18Join_0_22 : part kit data 2 2 1 [17, 34] (win p22_18 0 22) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=12) (m:=10) block2221_18_0_12 block2221_18_12_22 (by decide +kernel)
theorem head2221_18 : [[17, 34]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_18) (n:=22) (by decide +kernel) block2221_18Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_18Unit : (win reps2 18 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 18 1 = [[17, 34]] by decide +kernel]
  exact head2221_18
theorem block2221_19_0_12 : part kit data 2 2 1 [17, 36] (win p22_19 0 12) 491688914866401174311771435068524747048710589246 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_19_12_23 : part kit data 2 2 1 [17, 36] (win p22_19 12 11) 1335189876765423123019253880559043382640205886657 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_19Join_0_23 : part kit data 2 2 1 [17, 36] (win p22_19 0 23) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=12) (m:=11) block2221_19_0_12 block2221_19_12_23 (by decide +kernel)
theorem head2221_19 : [[17, 36]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_19) (n:=23) (by decide +kernel) block2221_19Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_19Unit : (win reps2 19 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 19 1 = [[17, 36]] by decide +kernel]
  exact head2221_19

end EFL13M33Three.QuadNine.OddFour.Tables.Y8
set_option Elab.async false

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_20_0_10 : part kit data 2 2 1 [17, 68] (win p22_20 0 10) 206062934019279633150508323610001894980091676747 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_20_10_21 : part kit data 2 2 1 [17, 68] (win p22_20 10 11) 1147680114138986968981211061688696480838855915317 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_20_21_23 : part kit data 2 2 1 [17, 68] (win p22_20 21 2) 473134352399044435563727887260361589218361737345 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_20Join_10_23 : part kit data 2 2 1 [17, 68] (win p22_20 10 13) 1255439057205295290400300671112856756705589950389 = true :=
  splitPart (i:=10) (n:=11) (m:=2) block2221_20_10_21 block2221_20_21_23 (by decide +kernel)
theorem block2221_20Join_0_23 : part kit data 2 2 1 [17, 68] (win p22_20 0 23) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=10) (m:=13) block2221_20_0_10 block2221_20Join_10_23 (by decide +kernel)
theorem head2221_20 : [[17, 68]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_20) (n:=23) (by decide +kernel) block2221_20Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_20Unit : (win reps2 20 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 20 1 = [[17, 68]] by decide +kernel]
  exact head2221_20
theorem block2221_21_0_11 : part kit data 2 2 1 [17, 96] (win p22_21 0 11) 1084356151355949197310445157396411952058661115785 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_21_11_23 : part kit data 2 2 1 [17, 96] (win p22_21 11 12) 1140367584897557649390524223031606792663172873462 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_21Join_0_23 : part kit data 2 2 1 [17, 96] (win p22_21 0 23) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=12) block2221_21_0_11 block2221_21_11_23 (by decide +kernel)
theorem head2221_21 : [[17, 96]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_21) (n:=23) (by decide +kernel) block2221_21Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_21Unit : (win reps2 21 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 21 1 = [[17, 96]] by decide +kernel]
  exact head2221_21
theorem block2221_22_0_11 : part kit data 2 2 1 [17, 132] (win p22_22 0 11) 776753665056751604256942715053440759592885834567 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_22_11_23 : part kit data 2 2 1 [17, 132] (win p22_22 11 12) 722748436650494787648215163568427822663283092776 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_22_23_25 : part kit data 2 2 1 [17, 132] (win p22_22 23 2) 11061176426870447417432216235198661178921125016 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_22Join_11_25 : part kit data 2 2 1 [17, 132] (win p22_22 11 14) 730598305766118366766162152879488785681871646136 = true :=
  splitPart (i:=11) (n:=12) (m:=2) block2221_22_11_23 block2221_22_23_25 (by decide +kernel)
theorem block2221_22Join_0_25 : part kit data 2 2 1 [17, 132] (win p22_22 0 25) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=14) block2221_22_0_11 block2221_22Join_11_25 (by decide +kernel)
theorem head2221_22 : [[17, 132]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_22) (n:=25) (by decide +kernel) block2221_22Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_22Unit : (win reps2 22 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 22 1 = [[17, 132]] by decide +kernel]
  exact head2221_22
theorem block2221_23_0_11 : part kit data 2 2 1 [17, 258] (win p22_23 0 11) 1419054063641714001511823153981000472848579187822 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_23_11_23 : part kit data 2 2 1 [17, 258] (win p22_23 11 12) 1117165074814593741548877084048054053757150034560 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_23_23_26 : part kit data 2 2 1 [17, 258] (win p22_23 23 3) 389641424745570532988205678665092020379840414097 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_23Join_11_26 : part kit data 2 2 1 [17, 258] (win p22_23 11 15) 1141428297165844753999124961401523799876693130129 = true :=
  splitPart (i:=11) (n:=12) (m:=3) block2221_23_11_23 block2221_23_23_26 (by decide +kernel)
theorem block2221_23Join_0_26 : part kit data 2 2 1 [17, 258] (win p22_23 0 26) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=15) block2221_23_0_11 block2221_23Join_11_26 (by decide +kernel)
theorem head2221_23 : [[17, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_23) (n:=26) (by decide +kernel) block2221_23Join_0_26) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_23Unit : (win reps2 23 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 23 1 = [[17, 258]] by decide +kernel]
  exact head2221_23
theorem block2221_24_0_11 : part kit data 2 2 1 [18, 36] (win p22_24 0 11) 650880530230558779301310243191942247827815679735 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_24_11_23 : part kit data 2 2 1 [18, 36] (win p22_24 11 12) 1267384970283316001610219181927100425113151978764 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_24Join_0_23 : part kit data 2 2 1 [18, 36] (win p22_24 0 23) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=12) block2221_24_0_11 block2221_24_11_23 (by decide +kernel)
theorem head2221_24 : [[18, 36]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_24) (n:=23) (by decide +kernel) block2221_24Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_24Unit : (win reps2 24 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 24 1 = [[18, 36]] by decide +kernel]
  exact head2221_24

end EFL13M33Three.QuadNine.OddFour.Tables.Y8

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_25_0_11 : part kit data 2 2 1 [18, 65] (win p22_25 0 11) 115123451485553931273997891468364863561607685888 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_25_11_24 : part kit data 2 2 1 [18, 65] (win p22_25 11 13) 1346367067290815162405717417125223396677674334399 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_25_24_25 : part kit data 2 2 1 [18, 65] (win p22_25 24 1) 11162112340924719165759483632775971656118352 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_25Join_11_25 : part kit data 2 2 1 [18, 65] (win p22_25 11 14) 1346378218514120345653459643756910940186199455999 = true :=
  splitPart (i:=11) (n:=13) (m:=1) block2221_25_11_24 block2221_25_24_25 (by decide +kernel)
theorem block2221_25Join_0_25 : part kit data 2 2 1 [18, 65] (win p22_25 0 25) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=14) block2221_25_0_11 block2221_25Join_11_25 (by decide +kernel)
theorem head2221_25 : [[18, 65]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_25) (n:=25) (by decide +kernel) block2221_25Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_25Unit : (win reps2 25 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 25 1 = [[18, 65]] by decide +kernel]
  exact head2221_25
theorem block2221_26_0_12 : part kit data 2 2 1 [18, 68] (win p22_26 0 12) 321857549131486610589945132886649635421722170358 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_26_12_23 : part kit data 2 2 1 [18, 68] (win p22_26 12 11) 1139645656227209219438036127194274524879028321289 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_26Join_0_23 : part kit data 2 2 1 [18, 68] (win p22_26 0 23) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=12) (m:=11) block2221_26_0_12 block2221_26_12_23 (by decide +kernel)
theorem head2221_26 : [[18, 68]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_26) (n:=23) (by decide +kernel) block2221_26Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_26Unit : (win reps2 26 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 26 1 = [[18, 68]] by decide +kernel]
  exact head2221_26
theorem block2221_27_0_11 : part kit data 2 2 1 [18, 96] (win p22_27 0 11) 1060205567605000089714995269211588824988906853335 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_27_11_23 : part kit data 2 2 1 [18, 96] (win p22_27 11 12) 404807375413020532241014241969983687387008841728 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_27_23_28 : part kit data 2 2 1 [18, 96] (win p22_27 23 5) 3624933456977203025958199659383927616840422440 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_27Join_11_28 : part kit data 2 2 1 [18, 96] (win p22_27 11 17) 404864189638232794959893433422760258531246341160 = true :=
  splitPart (i:=11) (n:=12) (m:=5) block2221_27_11_23 block2221_27_23_28 (by decide +kernel)
theorem block2221_27Join_0_28 : part kit data 2 2 1 [18, 96] (win p22_27 0 28) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=17) block2221_27_0_11 block2221_27Join_11_28 (by decide +kernel)
theorem head2221_27 : [[18, 96]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_27) (n:=28) (by decide +kernel) block2221_27Join_0_28) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_27Unit : (win reps2 27 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 27 1 = [[18, 96]] by decide +kernel]
  exact head2221_27
theorem block2221_28_0_11 : part kit data 2 2 1 [18, 129] (win p22_28 0 11) 24280909000038280677367616147273491491774817743 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_28_11_23 : part kit data 2 2 1 [18, 129] (win p22_28 11 12) 1242716587790028154301176294431741014278108346928 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_28_23_27 : part kit data 2 2 1 [18, 129] (win p22_28 23 4) 194515642091505320428491884981004792844775325696 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_28Join_11_27 : part kit data 2 2 1 [18, 129] (win p22_28 11 16) 1437226480470651593801216094491298099601074027056 = true :=
  splitPart (i:=11) (n:=12) (m:=4) block2221_28_11_23 block2221_28_23_27 (by decide +kernel)
theorem block2221_28Join_0_27 : part kit data 2 2 1 [18, 129] (win p22_28 0 27) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=16) block2221_28_0_11 block2221_28Join_11_27 (by decide +kernel)
theorem head2221_28 : [[18, 129]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_28) (n:=27) (by decide +kernel) block2221_28Join_0_27) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_28Unit : (win reps2 28 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 28 1 = [[18, 129]] by decide +kernel]
  exact head2221_28
theorem block2221_29_0_10 : part kit data 2 2 1 [18, 132] (win p22_29 0 10) 22888517545876232822422151757291463230620218493 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_29_10_21 : part kit data 2 2 1 [18, 132] (win p22_29 10 11) 684934340671143963939382808721191935400038751106 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_29_21_25 : part kit data 2 2 1 [18, 132] (win p22_29 21 4) 867858595246814721920295114772725155430139301888 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_29Join_10_25 : part kit data 2 2 1 [18, 132] (win p22_29 10 15) 1461449083563508306351028128339958745069430233986 = true :=
  splitPart (i:=10) (n:=11) (m:=4) block2221_29_10_21 block2221_29_21_25 (by decide +kernel)
theorem block2221_29Join_0_25 : part kit data 2 2 1 [18, 132] (win p22_29 0 25) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=10) (m:=15) block2221_29_0_10 block2221_29Join_10_25 (by decide +kernel)
theorem head2221_29 : [[18, 132]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_29) (n:=25) (by decide +kernel) block2221_29Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_29Unit : (win reps2 29 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 29 1 = [[18, 132]] by decide +kernel]
  exact head2221_29

end EFL13M33Three.QuadNine.OddFour.Tables.Y8

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_30_0_11 : part kit data 2 2 1 [18, 257] (win p22_30 0 11) 657832928947768987024452211877932902577619034992 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_30_11_23 : part kit data 2 2 1 [18, 257] (win p22_30 11 12) 900766496298518418500694373704608525968411638927 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_30_23_24 : part kit data 2 2 1 [18, 257] (win p22_30 23 1) 6149008714205448604711694470350955872256 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_30Join_11_24 : part kit data 2 2 1 [18, 257] (win p22_30 11 13) 900766501766962398864265975857903078696913648783 = true :=
  splitPart (i:=11) (n:=12) (m:=1) block2221_30_11_23 block2221_30_23_24 (by decide +kernel)
theorem block2221_30Join_0_24 : part kit data 2 2 1 [18, 257] (win p22_30 0 24) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=13) block2221_30_0_11 block2221_30Join_11_24 (by decide +kernel)
theorem head2221_30 : [[18, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_30) (n:=24) (by decide +kernel) block2221_30Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_30Unit : (win reps2 30 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 30 1 = [[18, 257]] by decide +kernel]
  exact head2221_30
theorem block2221_31_0_11 : part kit data 2 2 1 [20, 40] (win p22_31 0 11) 1337150754767769419405109570687092011117795259277 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_31_11_23 : part kit data 2 2 1 [20, 40] (win p22_31 11 12) 489731876441604308401983254662348507869709666351 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_31_23_25 : part kit data 2 2 1 [20, 40] (win p22_31 23 2) 1531272598255548058478544464825540428880 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_31Join_11_25 : part kit data 2 2 1 [20, 40] (win p22_31 11 14) 489731877972876906657530708677983165380662742143 = true :=
  splitPart (i:=11) (n:=12) (m:=2) block2221_31_11_23 block2221_31_23_25 (by decide +kernel)
theorem block2221_31Join_0_25 : part kit data 2 2 1 [20, 40] (win p22_31 0 25) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=14) block2221_31_0_11 block2221_31Join_11_25 (by decide +kernel)
theorem head2221_31 : [[20, 40]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_31) (n:=25) (by decide +kernel) block2221_31Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_31Unit : (win reps2 31 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 31 1 = [[20, 40]] by decide +kernel]
  exact head2221_31
theorem block2221_32_0_11 : part kit data 2 2 1 [20, 65] (win p22_32 0 11) 1303822417693958692939434036658684668380710824517 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_32_11_23 : part kit data 2 2 1 [20, 65] (win p22_32 11 12) 883434409978640053245064778744609342399929626882 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_32_23_25 : part kit data 2 2 1 [20, 65] (win p22_32 23 2) 736460181173493513086445074348519798155220354232 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_32Join_11_25 : part kit data 2 2 1 [20, 65] (win p22_32 11 14) 889143772444146811364543933057240279205217023418 = true :=
  splitPart (i:=11) (n:=12) (m:=2) block2221_32_11_23 block2221_32_23_25 (by decide +kernel)
theorem block2221_32Join_0_25 : part kit data 2 2 1 [20, 65] (win p22_32 0 25) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=14) block2221_32_0_11 block2221_32Join_11_25 (by decide +kernel)
theorem head2221_32 : [[20, 65]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_32) (n:=25) (by decide +kernel) block2221_32Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_32Unit : (win reps2 32 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 32 1 = [[20, 65]] by decide +kernel]
  exact head2221_32
theorem block2221_33_0_12 : part kit data 2 2 1 [20, 72] (win p22_33 0 12) 676923760800589585510686744846118504788614716923 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_33_12_24 : part kit data 2 2 1 [20, 72] (win p22_33 12 12) 787475582480015343881552304881406481971281916621 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_33_24_25 : part kit data 2 2 1 [20, 72] (win p22_33 24 1) 365376803236303491375633071034890290066979030025 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_33Join_12_25 : part kit data 2 2 1 [20, 72] (win p22_33 12 13) 1152852385716318835257182958064657542779911534285 = true :=
  splitPart (i:=12) (n:=12) (m:=1) block2221_33_12_24 block2221_33_24_25 (by decide +kernel)
theorem block2221_33Join_0_25 : part kit data 2 2 1 [20, 72] (win p22_33 0 25) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=12) (m:=13) block2221_33_0_12 block2221_33Join_12_25 (by decide +kernel)
theorem head2221_33 : [[20, 72]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_33) (n:=25) (by decide +kernel) block2221_33Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_33Unit : (win reps2 33 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 33 1 = [[20, 72]] by decide +kernel]
  exact head2221_33
theorem block2221_34_0_11 : part kit data 2 2 1 [20, 96] (win p22_34 0 11) 112263726257969684611188138629812193351138840875 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_34_11_24 : part kit data 2 2 1 [20, 96] (win p22_34 11 13) 1450037279370291812457796624068886690497092612055 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_34Join_0_24 : part kit data 2 2 1 [20, 96] (win p22_34 0 24) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=13) block2221_34_0_11 block2221_34_11_24 (by decide +kernel)
theorem head2221_34 : [[20, 96]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_34) (n:=24) (by decide +kernel) block2221_34Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_34Unit : (win reps2 34 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 34 1 = [[20, 96]] by decide +kernel]
  exact head2221_34

end EFL13M33Three.QuadNine.OddFour.Tables.Y8

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_35_0_11 : part kit data 2 2 1 [20, 129] (win p22_35 0 11) 1433378604051138255313809629574319793019853422 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_35_11_23 : part kit data 2 2 1 [20, 129] (win p22_35 11 12) 1460066818982530768375962023048789747846547989904 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_35_23_26 : part kit data 2 2 1 [20, 129] (win p22_35 23 3) 2855935471354951568268007997856741440161316993 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_35Join_11_26 : part kit data 2 2 1 [20, 129] (win p22_35 11 15) 1460068259068473800182103787700605113204354278801 = true :=
  splitPart (i:=11) (n:=12) (m:=3) block2221_35_11_23 block2221_35_23_26 (by decide +kernel)
theorem block2221_35Join_0_26 : part kit data 2 2 1 [20, 129] (win p22_35 0 26) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=15) block2221_35_0_11 block2221_35Join_11_26 (by decide +kernel)
theorem head2221_35 : [[20, 129]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_35) (n:=26) (by decide +kernel) block2221_35Join_0_26) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_35Unit : (win reps2 35 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 35 1 = [[20, 129]] by decide +kernel]
  exact head2221_35
theorem block2221_36_0_11 : part kit data 2 2 1 [20, 136] (win p22_36 0 11) 472214463070675591492627095809703751522816969451 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_36_11_22 : part kit data 2 2 1 [20, 136] (win p22_36 11 11) 710059324586629195906819630314785245633721960087 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_36_22_28 : part kit data 2 2 1 [20, 136] (win p22_36 22 6) 831215916605723295842928092810346853862096713089 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_36Join_11_28 : part kit data 2 2 1 [20, 136] (win p22_36 11 17) 1449931367081096978371953726486934545478314342295 = true :=
  splitPart (i:=11) (n:=11) (m:=6) block2221_36_11_22 block2221_36_22_28 (by decide +kernel)
theorem block2221_36Join_0_28 : part kit data 2 2 1 [20, 136] (win p22_36 0 28) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=17) block2221_36_0_11 block2221_36Join_11_28 (by decide +kernel)
theorem head2221_36 : [[20, 136]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_36) (n:=28) (by decide +kernel) block2221_36Join_0_28) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_36Unit : (win reps2 36 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 36 1 = [[20, 136]] by decide +kernel]
  exact head2221_36
theorem block2221_37_0_12 : part kit data 2 2 1 [20, 257] (win p22_37 0 12) 1232279708069887788167452022029053103344055119565 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_37_12_24 : part kit data 2 2 1 [20, 257] (win p22_37 12 12) 603162569728588013412282485945505311873988408755 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_37Join_0_24 : part kit data 2 2 1 [20, 257] (win p22_37 0 24) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=12) (m:=12) block2221_37_0_12 block2221_37_12_24 (by decide +kernel)
theorem head2221_37 : [[20, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_37) (n:=24) (by decide +kernel) block2221_37Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_37Unit : (win reps2 37 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 37 1 = [[20, 257]] by decide +kernel]
  exact head2221_37
theorem block2221_38_0_11 : part kit data 2 2 1 [20, 258] (win p22_38 0 11) 900236624420869355117008464427892913541269986372 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_38_11_23 : part kit data 2 2 1 [20, 258] (win p22_38 11 12) 1300566425697598584350837058256764065935348426112 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_38_23_28 : part kit data 2 2 1 [20, 258] (win p22_38 23 5) 365388303599950959593853413777973050559933973371 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_38Join_11_28 : part kit data 2 2 1 [20, 258] (win p22_38 11 17) 1300579318412285515316890659048936098849331308539 = true :=
  splitPart (i:=11) (n:=12) (m:=5) block2221_38_11_23 block2221_38_23_28 (by decide +kernel)
theorem block2221_38Join_0_28 : part kit data 2 2 1 [20, 258] (win p22_38 0 28) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=17) block2221_38_0_11 block2221_38Join_11_28 (by decide +kernel)
theorem head2221_38 : [[20, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_38) (n:=28) (by decide +kernel) block2221_38Join_0_28) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_38Unit : (win reps2 38 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 38 1 = [[20, 258]] by decide +kernel]
  exact head2221_38
theorem block2221_39_0_11 : part kit data 2 2 1 [48, 65] (win p22_39 0 11) 483498812118222489804187662620959540951210343390 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_39_11_24 : part kit data 2 2 1 [48, 65] (win p22_39 11 13) 993702555319509548450951711400797578156237112481 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_39_24_25 : part kit data 2 2 1 [48, 65] (win p22_39 24 1) 7136287506725931885547476506112791576716510208 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_39Join_11_25 : part kit data 2 2 1 [48, 65] (win p22_39 11 14) 1000838799227557218591258556662038774945465484449 = true :=
  splitPart (i:=11) (n:=13) (m:=1) block2221_39_11_24 block2221_39_24_25 (by decide +kernel)
theorem block2221_39Join_0_25 : part kit data 2 2 1 [48, 65] (win p22_39 0 25) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=14) block2221_39_0_11 block2221_39Join_11_25 (by decide +kernel)
theorem head2221_39 : [[48, 65]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_39) (n:=25) (by decide +kernel) block2221_39Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_39Unit : (win reps2 39 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 39 1 = [[48, 65]] by decide +kernel]
  exact head2221_39

end EFL13M33Three.QuadNine.OddFour.Tables.Y8

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_40_0_11 : part kit data 2 2 1 [48, 68] (win p22_40 0 11) 1016256059214677762765465834757898278677373382201 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_40_11_22 : part kit data 2 2 1 [48, 68] (win p22_40 11 11) 1267342252782505071837456731242405812041807238630 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_40Join_0_22 : part kit data 2 2 1 [48, 68] (win p22_40 0 22) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=11) block2221_40_0_11 block2221_40_11_22 (by decide +kernel)
theorem head2221_40 : [[48, 68]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_40) (n:=22) (by decide +kernel) block2221_40Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_40Unit : (win reps2 40 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 40 1 = [[48, 68]] by decide +kernel]
  exact head2221_40
theorem block2221_41_0_11 : part kit data 2 2 1 [48, 257] (win p22_41 0 11) 297753925303392317061120592689883261256152871464 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_41_11_21 : part kit data 2 2 1 [48, 257] (win p22_41 11 10) 1255091567274359803143043985999268221612965604823 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_41Join_0_21 : part kit data 2 2 1 [48, 257] (win p22_41 0 21) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=10) block2221_41_0_11 block2221_41_11_21 (by decide +kernel)
theorem head2221_41 : [[48, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_41) (n:=21) (by decide +kernel) block2221_41Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_41Unit : (win reps2 41 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 41 1 = [[48, 257]] by decide +kernel]
  exact head2221_41
theorem block2221_42_0_11 : part kit data 2 2 1 [48, 258] (win p22_42 0 11) 239898411199927114481720357611923629026828875644 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_42_11_23 : part kit data 2 2 1 [48, 258] (win p22_42 11 12) 1404290935827137404547584672329090781274107612291 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_42_23_24 : part kit data 2 2 1 [48, 258] (win p22_42 23 1) 91343859149794901771764568487027916983249141760 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_42Join_11_24 : part kit data 2 2 1 [48, 258] (win p22_42 11 13) 1404290937198900696197657294370684594781722840195 = true :=
  splitPart (i:=11) (n:=12) (m:=1) block2221_42_11_23 block2221_42_23_24 (by decide +kernel)
theorem block2221_42Join_0_24 : part kit data 2 2 1 [48, 258] (win p22_42 0 24) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=13) block2221_42_0_11 block2221_42Join_11_24 (by decide +kernel)
theorem head2221_42 : [[48, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_42) (n:=24) (by decide +kernel) block2221_42Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_42Unit : (win reps2 42 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 42 1 = [[48, 258]] by decide +kernel]
  exact head2221_42
theorem block2221_43_0_11 : part kit data 2 2 1 [65, 132] (win p22_43 0 11) 868721929746767269682966123446486047129834881433 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_43_11_22 : part kit data 2 2 1 [65, 132] (win p22_43 11 11) 1346363059491016234391915702795327267904585464352 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_43_22_29 : part kit data 2 2 1 [65, 132] (win p22_43 22 7) 25694044202433020356619862633398784791052027206 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_43Join_11_29 : part kit data 2 2 1 [65, 132] (win p22_43 11 18) 1369202510306715661059181273911046519473053892454 = true :=
  splitPart (i:=11) (n:=11) (m:=7) block2221_43_11_22 block2221_43_22_29 (by decide +kernel)
theorem block2221_43Join_0_29 : part kit data 2 2 1 [65, 132] (win p22_43 0 29) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=18) block2221_43_0_11 block2221_43Join_11_29 (by decide +kernel)
theorem head2221_43 : [[65, 132]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_43) (n:=29) (by decide +kernel) block2221_43Join_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_43Unit : (win reps2 43 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 43 1 = [[65, 132]] by decide +kernel]
  exact head2221_43
theorem block2221_44_0_12 : part kit data 2 2 1 [65, 144] (win p22_44 0 12) 1136441064945934947095937923325483722666593741994 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_44_12_24 : part kit data 2 2 1 [65, 144] (win p22_44 12 12) 1375514911690194332927583478764458125306387781189 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_44_24_25 : part kit data 2 2 1 [65, 144] (win p22_44 24 1) 45671975932886878481543318227946656611296084240 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_44Join_12_25 : part kit data 2 2 1 [65, 144] (win p22_44 12 13) 1421186843981867653719385952795436368115748591445 = true :=
  splitPart (i:=12) (n:=12) (m:=1) block2221_44_12_24 block2221_44_24_25 (by decide +kernel)
theorem block2221_44Join_0_25 : part kit data 2 2 1 [65, 144] (win p22_44 0 25) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=12) (m:=13) block2221_44_0_12 block2221_44Join_12_25 (by decide +kernel)
theorem head2221_44 : [[65, 144]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_44) (n:=25) (by decide +kernel) block2221_44Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_44Unit : (win reps2 44 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 44 1 = [[65, 144]] by decide +kernel]
  exact head2221_44

end EFL13M33Three.QuadNine.OddFour.Tables.Y8

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_45_0_11 : part kit data 2 2 1 [65, 258] (win p22_45 0 11) 764567405334172385856730111234813590781967103895 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_45_11_22 : part kit data 2 2 1 [65, 258] (win p22_45 11 11) 1381600297777489495951936862424621580659626466424 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_45_22_28 : part kit data 2 2 1 [65, 258] (win p22_45 22 6) 962556352107096168012882173274916173383494270976 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_45Join_11_28 : part kit data 2 2 1 [65, 258] (win p22_45 11 17) 1430718039270344224783779571687801883951872203896 = true :=
  splitPart (i:=11) (n:=11) (m:=6) block2221_45_11_22 block2221_45_22_28 (by decide +kernel)
theorem block2221_45Join_0_28 : part kit data 2 2 1 [65, 258] (win p22_45 0 28) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=17) block2221_45_0_11 block2221_45Join_11_28 (by decide +kernel)
theorem head2221_45 : [[65, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_45) (n:=28) (by decide +kernel) block2221_45Join_0_28) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_45Unit : (win reps2 45 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 45 1 = [[65, 258]] by decide +kernel]
  exact head2221_45
theorem block2221_46_0_11 : part kit data 2 2 1 [68, 136] (win p22_46 0 11) 308907749287059122940219885183610154623734338346 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_46_11_22 : part kit data 2 2 1 [68, 136] (win p22_46 11 11) 505248199428015353909146430061720843192135116816 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_46_22_27 : part kit data 2 2 1 [68, 136] (win p22_46 22 5) 738690237935026706719545940225875047571708773589 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_46Join_11_27 : part kit data 2 2 1 [68, 136] (win p22_46 11 16) 1243938088828827739163713642422720004871773088981 = true :=
  splitPart (i:=11) (n:=11) (m:=5) block2221_46_11_22 block2221_46_22_27 (by decide +kernel)
theorem block2221_46Join_0_27 : part kit data 2 2 1 [68, 136] (win p22_46 0 27) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=16) block2221_46_0_11 block2221_46Join_11_27 (by decide +kernel)
theorem head2221_46 : [[68, 136]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_46) (n:=27) (by decide +kernel) block2221_46Join_0_27) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_46Unit : (win reps2 46 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 46 1 = [[68, 136]] by decide +kernel]
  exact head2221_46
theorem block2221_47_0_11 : part kit data 2 2 1 [68, 144] (win p22_47 0 11) 642459225515817273021209702298410367786982010548 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_47_11_22 : part kit data 2 2 1 [68, 144] (win p22_47 11 11) 1115420164850144594836658536090086531865977935210 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_47_22_27 : part kit data 2 2 1 [68, 144] (win p22_47 22 5) 1165127194734885964945279863412318494275844178945 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_47Join_11_27 : part kit data 2 2 1 [68, 144] (win p22_47 11 16) 1184420434688565914350968196410150122361111041387 = true :=
  splitPart (i:=11) (n:=11) (m:=5) block2221_47_11_22 block2221_47_22_27 (by decide +kernel)
theorem block2221_47Join_0_27 : part kit data 2 2 1 [68, 144] (win p22_47 0 27) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=16) block2221_47_0_11 block2221_47Join_11_27 (by decide +kernel)
theorem head2221_47 : [[68, 144]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_47) (n:=27) (by decide +kernel) block2221_47Join_0_27) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_47Unit : (win reps2 47 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 47 1 = [[68, 144]] by decide +kernel]
  exact head2221_47
theorem block2221_48_0_11 : part kit data 2 2 1 [68, 257] (win p22_48 0 11) 483187300013986148616348152950624287391543548521 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_48_11_23 : part kit data 2 2 1 [68, 257] (win p22_48 11 12) 1116759102437360458435027890739666821789548786694 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_48_23_27 : part kit data 2 2 1 [68, 257] (win p22_48 23 4) 603727522470492861996948242280154165911434036624 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_48Join_11_27 : part kit data 2 2 1 [68, 257] (win p22_48 11 16) 1346545987088102604496129574312804820948813854102 = true :=
  splitPart (i:=11) (n:=12) (m:=4) block2221_48_11_23 block2221_48_23_27 (by decide +kernel)
theorem block2221_48Join_0_27 : part kit data 2 2 1 [68, 257] (win p22_48 0 27) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=16) block2221_48_0_11 block2221_48Join_11_27 (by decide +kernel)
theorem head2221_48 : [[68, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_48) (n:=27) (by decide +kernel) block2221_48Join_0_27) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_48Unit : (win reps2 48 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 48 1 = [[68, 257]] by decide +kernel]
  exact head2221_48
theorem block2221_49_0_11 : part kit data 2 2 1 [68, 258] (win p22_49 0 11) 1005322440301697474348069239706837231436193421595 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_49_11_23 : part kit data 2 2 1 [68, 258] (win p22_49 11 12) 1118370598018210349432113693353388326031086581444 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_49_23_29 : part kit data 2 2 1 [68, 258] (win p22_49 23 6) 79984417372435421255298708927883693405822779424 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_49Join_11_29 : part kit data 2 2 1 [68, 258] (win p22_49 11 18) 1186934240747527454836170067498079257214138185444 = true :=
  splitPart (i:=11) (n:=12) (m:=6) block2221_49_11_23 block2221_49_23_29 (by decide +kernel)
theorem block2221_49Join_0_29 : part kit data 2 2 1 [68, 258] (win p22_49 0 29) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=11) (m:=18) block2221_49_0_11 block2221_49Join_11_29 (by decide +kernel)
theorem head2221_49 : [[68, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_49) (n:=29) (by decide +kernel) block2221_49Join_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_49Unit : (win reps2 49 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 49 1 = [[68, 258]] by decide +kernel]
  exact head2221_49

end EFL13M33Three.QuadNine.OddFour.Tables.Y8

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_50_0_10 : part kit data 2 2 1 [96, 144] (win p22_50 0 10) 52997277366067710650961896413852343684528641690 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_50_10_22 : part kit data 2 2 1 [96, 144] (win p22_50 10 12) 1300735658302108426694992044789775362945445752269 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_50_22_26 : part kit data 2 2 1 [96, 144] (win p22_50 22 4) 484606737583650603793010666092153189285672262816 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_50Join_10_26 : part kit data 2 2 1 [96, 144] (win p22_50 10 16) 1415640641984518360047623271126504605729029062125 = true :=
  splitPart (i:=10) (n:=12) (m:=4) block2221_50_10_22 block2221_50_22_26 (by decide +kernel)
theorem block2221_50Join_0_26 : part kit data 2 2 1 [96, 144] (win p22_50 0 26) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=10) (m:=16) block2221_50_0_10 block2221_50Join_10_26 (by decide +kernel)
theorem head2221_50 : [[96, 144]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_50) (n:=26) (by decide +kernel) block2221_50Join_0_26) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_50Unit : (win reps2 50 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 50 1 = [[96, 144]] by decide +kernel]
  exact head2221_50
theorem block2221_51_0_12 : part kit data 2 2 1 [96, 257] (win p22_51 0 12) 1288675596275211040039030420755773905266635566063 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_51_12_25 : part kit data 2 2 1 [96, 257] (win p22_51 12 13) 547344758642354482642450488138879542450334340116 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_51Join_0_25 : part kit data 2 2 1 [96, 257] (win p22_51 0 25) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=12) (m:=13) block2221_51_0_12 block2221_51_12_25 (by decide +kernel)
theorem head2221_51 : [[96, 257]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_51) (n:=25) (by decide +kernel) block2221_51Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_51Unit : (win reps2 51 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 51 1 = [[96, 257]] by decide +kernel]
  exact head2221_51
theorem block2221_52_0_12 : part kit data 2 2 1 [96, 258] (win p22_52 0 12) 1335641926792770068710067923513116176610838321153 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_52_12_24 : part kit data 2 2 1 [96, 258] (win p22_52 12 12) 1208070360474683311576762276131774149884293539514 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_52_24_27 : part kit data 2 2 1 [96, 258] (win p22_52 24 3) 762150311631518552963025380138819377891465237956 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_52Join_12_27 : part kit data 2 2 1 [96, 258] (win p22_52 12 15) 1230906323728205526687819163628286443695303423998 = true :=
  splitPart (i:=12) (n:=12) (m:=3) block2221_52_12_24 block2221_52_24_27 (by decide +kernel)
theorem block2221_52Join_0_27 : part kit data 2 2 1 [96, 258] (win p22_52 0 27) 1461501637330902918203684832716283019655932542975 = true :=
  splitPart (i:=0) (n:=12) (m:=15) block2221_52_0_12 block2221_52Join_12_27 (by decide +kernel)
theorem head2221_52 : [[96, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_52) (n:=27) (by decide +kernel) block2221_52Join_0_27) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_52Unit : (win reps2 52 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 52 1 = [[96, 258]] by decide +kernel]
  exact head2221_52

end EFL13M33Three.QuadNine.OddFour.Tables.Y8

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book2221Join_1_3 : (win reps2 1 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head2221_1Unit head2221_2Unit
theorem book2221Join_0_3 : (win reps2 0 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head2221_0Unit book2221Join_1_3
theorem book2221Join_4_6 : (win reps2 4 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=4) (n:=1) (m:=1) head2221_4Unit head2221_5Unit
theorem book2221Join_3_6 : (win reps2 3 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=3) (n:=1) (m:=2) head2221_3Unit book2221Join_4_6
theorem book2221Join_0_6 : (win reps2 0 6).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=3) (m:=3) book2221Join_0_3 book2221Join_3_6
theorem book2221Join_7_9 : (win reps2 7 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=7) (n:=1) (m:=1) head2221_7Unit head2221_8Unit
theorem book2221Join_6_9 : (win reps2 6 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=6) (n:=1) (m:=2) head2221_6Unit book2221Join_7_9
theorem book2221Join_9_11 : (win reps2 9 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=9) (n:=1) (m:=1) head2221_9Unit head2221_10Unit
theorem book2221Join_11_13 : (win reps2 11 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=11) (n:=1) (m:=1) head2221_11Unit head2221_12Unit
theorem book2221Join_9_13 : (win reps2 9 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=9) (n:=2) (m:=2) book2221Join_9_11 book2221Join_11_13
theorem book2221Join_6_13 : (win reps2 6 7).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=6) (n:=3) (m:=4) book2221Join_6_9 book2221Join_9_13
theorem book2221Join_0_13 : (win reps2 0 13).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=6) (m:=7) book2221Join_0_6 book2221Join_6_13
theorem book2221Join_14_16 : (win reps2 14 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=14) (n:=1) (m:=1) head2221_14Unit head2221_15Unit
theorem book2221Join_13_16 : (win reps2 13 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=13) (n:=1) (m:=2) head2221_13Unit book2221Join_14_16
theorem book2221Join_17_19 : (win reps2 17 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=17) (n:=1) (m:=1) head2221_17Unit head2221_18Unit
theorem book2221Join_16_19 : (win reps2 16 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=16) (n:=1) (m:=2) head2221_16Unit book2221Join_17_19
theorem book2221Join_13_19 : (win reps2 13 6).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=13) (n:=3) (m:=3) book2221Join_13_16 book2221Join_16_19
theorem book2221Join_20_22 : (win reps2 20 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=20) (n:=1) (m:=1) head2221_20Unit head2221_21Unit
theorem book2221Join_19_22 : (win reps2 19 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=19) (n:=1) (m:=2) head2221_19Unit book2221Join_20_22
theorem book2221Join_22_24 : (win reps2 22 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=22) (n:=1) (m:=1) head2221_22Unit head2221_23Unit
theorem book2221Join_24_26 : (win reps2 24 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=24) (n:=1) (m:=1) head2221_24Unit head2221_25Unit
theorem book2221Join_22_26 : (win reps2 22 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=22) (n:=2) (m:=2) book2221Join_22_24 book2221Join_24_26
theorem book2221Join_19_26 : (win reps2 19 7).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=19) (n:=3) (m:=4) book2221Join_19_22 book2221Join_22_26
theorem book2221Join_13_26 : (win reps2 13 13).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=13) (n:=6) (m:=7) book2221Join_13_19 book2221Join_19_26
theorem book2221Join_0_26 : (win reps2 0 26).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=13) (m:=13) book2221Join_0_13 book2221Join_13_26
theorem book2221Join_27_29 : (win reps2 27 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=27) (n:=1) (m:=1) head2221_27Unit head2221_28Unit
theorem book2221Join_26_29 : (win reps2 26 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=26) (n:=1) (m:=2) head2221_26Unit book2221Join_27_29
theorem book2221Join_30_32 : (win reps2 30 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=30) (n:=1) (m:=1) head2221_30Unit head2221_31Unit
theorem book2221Join_29_32 : (win reps2 29 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=29) (n:=1) (m:=2) head2221_29Unit book2221Join_30_32
theorem book2221Join_26_32 : (win reps2 26 6).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=26) (n:=3) (m:=3) book2221Join_26_29 book2221Join_29_32
theorem book2221Join_33_35 : (win reps2 33 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=33) (n:=1) (m:=1) head2221_33Unit head2221_34Unit
theorem book2221Join_32_35 : (win reps2 32 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=32) (n:=1) (m:=2) head2221_32Unit book2221Join_33_35
theorem book2221Join_35_37 : (win reps2 35 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=35) (n:=1) (m:=1) head2221_35Unit head2221_36Unit
theorem book2221Join_37_39 : (win reps2 37 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=37) (n:=1) (m:=1) head2221_37Unit head2221_38Unit
theorem book2221Join_35_39 : (win reps2 35 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=35) (n:=2) (m:=2) book2221Join_35_37 book2221Join_37_39
theorem book2221Join_32_39 : (win reps2 32 7).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=32) (n:=3) (m:=4) book2221Join_32_35 book2221Join_35_39
theorem book2221Join_26_39 : (win reps2 26 13).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=26) (n:=6) (m:=7) book2221Join_26_32 book2221Join_32_39
theorem book2221Join_40_42 : (win reps2 40 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=40) (n:=1) (m:=1) head2221_40Unit head2221_41Unit
theorem book2221Join_39_42 : (win reps2 39 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=39) (n:=1) (m:=2) head2221_39Unit book2221Join_40_42
theorem book2221Join_42_44 : (win reps2 42 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=42) (n:=1) (m:=1) head2221_42Unit head2221_43Unit
theorem book2221Join_44_46 : (win reps2 44 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=44) (n:=1) (m:=1) head2221_44Unit head2221_45Unit
theorem book2221Join_42_46 : (win reps2 42 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=42) (n:=2) (m:=2) book2221Join_42_44 book2221Join_44_46
theorem book2221Join_39_46 : (win reps2 39 7).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=39) (n:=3) (m:=4) book2221Join_39_42 book2221Join_42_46
theorem book2221Join_47_49 : (win reps2 47 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=47) (n:=1) (m:=1) head2221_47Unit head2221_48Unit
theorem book2221Join_46_49 : (win reps2 46 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=46) (n:=1) (m:=2) head2221_46Unit book2221Join_47_49
theorem book2221Join_49_51 : (win reps2 49 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=49) (n:=1) (m:=1) head2221_49Unit head2221_50Unit
theorem book2221Join_51_53 : (win reps2 51 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=51) (n:=1) (m:=1) head2221_51Unit head2221_52Unit
theorem book2221Join_49_53 : (win reps2 49 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=49) (n:=2) (m:=2) book2221Join_49_51 book2221Join_51_53
theorem book2221Join_46_53 : (win reps2 46 7).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=46) (n:=3) (m:=4) book2221Join_46_49 book2221Join_49_53
theorem book2221Join_39_53 : (win reps2 39 14).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=39) (n:=7) (m:=7) book2221Join_39_46 book2221Join_46_53
theorem book2221Join_26_53 : (win reps2 26 27).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=26) (n:=13) (m:=14) book2221Join_26_39 book2221Join_39_53
theorem book2221Join_0_53 : (win reps2 0 53).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=26) (m:=27) book2221Join_0_26 book2221Join_26_53
theorem book2221 : (kit.heads 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  endAll (xs:=reps2) (n:=53) (by decide +kernel) book2221Join_0_53

end EFL13M33Three.QuadNine.OddFour.Tables.Y8

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem allBook : Book kit data bundle :=
  dispatch kit data bundle book4300 book4210 book4111 book3310 book3220 book3211 book2221
theorem allPending : kit.Pending bundle := pending kit data bundle allFacts allBook

end EFL13M33Three.QuadNine.OddFour.Tables.Y8
namespace EFL13M33Three.QuadNine.OddFour.Tables.Y8
open OddThree.OrbitRows
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem cellInput : OddFour.CellsOK kit := OddFour.Cells.Y8.asCells (K:=kit) (by decide +kernel)
theorem assembled : ∃ K : Slim.Kit roots, OddFour.CellsOK K ∧ K.Checked := by
  refine ⟨kit,cellInput,?_⟩
  intro a b c d hs q hq
  exact ⟨kit.lookup bundle a b q, allPending a b c d hs q hq⟩
end EFL13M33Three.QuadNine.OddFour.Tables.Y8
