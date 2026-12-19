module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY9G2
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY9G10
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY9G14
@[expose] public section
set_option Elab.async false

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y9
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_10_0_16 : part kit data 2 1 1 [5, 40, 130] (win p32_10 0 16) 22275432453058766904099098590800843274121641535 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_10_16_33 : part kit data 2 1 1 [5, 40, 130] (win p32_10 16 17) 48885932421441092252341845696186547694371794943 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_10_33_38 : part kit data 2 1 1 [5, 40, 130] (win p32_10 33 5) 73005673521167593278059782788342098375495590986 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_10Join_16_38 : part kit data 2 1 1 [5, 40, 130] (win p32_10 16 22) 73363787869986055923359038592060297941062512639 = true :=
  splitPart (i:=16) (n:=17) (m:=5) block3211_10_16_33 block3211_10_33_38 (by decide +kernel)
theorem block3211_10Join_0_38 : part kit data 2 1 1 [5, 40, 130] (win p32_10 0 38) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=16) (m:=22) block3211_10_0_16 block3211_10Join_16_38 (by decide +kernel)
theorem head3211_10 : [[5, 40, 130]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_10) (n:=38) (by decide +kernel) block3211_10Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_10Unit : (win reps3 10 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 10 1 = [[5, 40, 130]] by decide +kernel]
  exact head3211_10
theorem block3211_11_0_18 : part kit data 2 1 1 [5, 40, 258] (win p32_11 0 18) 36430966730517882927023375841470971600659546111 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_11_18_32 : part kit data 2 1 1 [5, 40, 258] (win p32_11 18 14) 68484002469833799116779315654903856701309446015 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_11Join_0_32 : part kit data 2 1 1 [5, 40, 258] (win p32_11 0 32) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=18) (m:=14) block3211_11_0_18 block3211_11_18_32 (by decide +kernel)
theorem head3211_11 : [[5, 40, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_11) (n:=32) (by decide +kernel) block3211_11Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_11Unit : (win reps3 11 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 11 1 = [[5, 40, 258]] by decide +kernel]
  exact head3211_11
theorem block3211_12_0_17 : part kit data 2 1 1 [5, 66, 136] (win p32_12 0 17) 72322012848959538632575879884770618428435726079 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_12_17_34 : part kit data 2 1 1 [5, 66, 136] (win p32_12 17 17) 44913530576752087183966932488232641387414028255 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_12Join_0_34 : part kit data 2 1 1 [5, 66, 136] (win p32_12 0 34) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=17) (m:=17) block3211_12_0_17 block3211_12_17_34 (by decide +kernel)
theorem head3211_12 : [[5, 66, 136]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_12) (n:=34) (by decide +kernel) block3211_12Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_12Unit : (win reps3 12 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 12 1 = [[5, 66, 136]] by decide +kernel]
  exact head3211_12
theorem block3211_13_0_18 : part kit data 2 1 1 [5, 80, 136] (win p32_13 0 18) 44241127176205148033231417548878917592827297791 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_13_18_33 : part kit data 2 1 1 [5, 80, 136] (win p32_13 18 15) 50928887712079748894839544438402339172190107503 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_13Join_0_33 : part kit data 2 1 1 [5, 80, 136] (win p32_13 0 33) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=18) (m:=15) block3211_13_0_18 block3211_13_18_33 (by decide +kernel)
theorem head3211_13 : [[5, 80, 136]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_13) (n:=33) (by decide +kernel) block3211_13Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_13Unit : (win reps3 13 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 13 1 = [[5, 80, 136]] by decide +kernel]
  exact head3211_13
theorem block3211_14_0_17 : part kit data 2 1 1 [5, 80, 258] (win p32_14 0 17) 85627892408657771903862348986166940428595494911 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_14_17_29 : part kit data 2 1 1 [5, 80, 258] (win p32_14 17 12) 19978014479920120271631877878970234145825844991 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_14Join_0_29 : part kit data 2 1 1 [5, 80, 258] (win p32_14 0 29) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=17) (m:=12) block3211_14_0_17 block3211_14_17_29 (by decide +kernel)
theorem head3211_14 : [[5, 80, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_14) (n:=29) (by decide +kernel) block3211_14Join_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_14Unit : (win reps3 14 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 14 1 = [[5, 80, 258]] by decide +kernel]
  exact head3211_14

end EFL13M33Three.QuadNine.OddFour.Tables.Y9

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y9
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_15_0_17 : part kit data 2 1 1 [12, 33, 66] (win p32_15 0 17) 55847991798362927180453354325259323373100912575 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_15_17_33 : part kit data 2 1 1 [12, 33, 66] (win p32_15 17 16) 39777734675871167563665066785594996069651576703 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_15Join_0_33 : part kit data 2 1 1 [12, 33, 66] (win p32_15 0 33) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=17) (m:=16) block3211_15_0_17 block3211_15_17_33 (by decide +kernel)
theorem head3211_15 : [[12, 33, 66]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_15) (n:=33) (by decide +kernel) block3211_15Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_15Unit : (win reps3 15 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 15 1 = [[12, 33, 66]] by decide +kernel]
  exact head3211_15
theorem block3211_16_0_17 : part kit data 2 1 1 [12, 33, 80] (win p32_16 0 17) 15685022999733226321813121146294314028117262335 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_16_17_34 : part kit data 2 1 1 [12, 33, 80] (win p32_16 17 17) 5029938482681739443786577128169595535937881855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_16_34_35 : part kit data 2 1 1 [12, 33, 80] (win p32_16 34 1) 75557712325776965187671855362701849271157653856 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_16Join_17_35 : part kit data 2 1 1 [12, 33, 80] (win p32_16 17 18) 79874026962105519331531976970192917128172128255 = true :=
  splitPart (i:=17) (n:=17) (m:=1) block3211_16_17_34 block3211_16_34_35 (by decide +kernel)
theorem block3211_16Join_0_35 : part kit data 2 1 1 [12, 33, 80] (win p32_16 0 35) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=17) (m:=18) block3211_16_0_17 block3211_16Join_17_35 (by decide +kernel)
theorem head3211_16 : [[12, 33, 80]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_16) (n:=35) (by decide +kernel) block3211_16Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_16Unit : (win reps3 16 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 16 1 = [[12, 33, 80]] by decide +kernel]
  exact head3211_16
theorem block3211_17_0_17 : part kit data 2 1 1 [12, 33, 130] (win p32_17 0 17) 20948085672785776240246333865547486312768978927 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_17_17_33 : part kit data 2 1 1 [12, 33, 130] (win p32_17 17 16) 9089627131151041255018007737257770365151594159 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_17_33_38 : part kit data 2 1 1 [12, 33, 130] (win p32_17 33 5) 79038371545561047683288860384510787068145959058 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_17Join_17_38 : part kit data 2 1 1 [12, 33, 130] (win p32_17 17 21) 79205958351581166446893385110122968902218532543 = true :=
  splitPart (i:=17) (n:=16) (m:=5) block3211_17_17_33 block3211_17_33_38 (by decide +kernel)
theorem block3211_17Join_0_38 : part kit data 2 1 1 [12, 33, 130] (win p32_17 0 38) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=17) (m:=21) block3211_17_0_17 block3211_17Join_17_38 (by decide +kernel)
theorem head3211_17 : [[12, 33, 130]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_17) (n:=38) (by decide +kernel) block3211_17Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_17Unit : (win reps3 17 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 17 1 = [[12, 33, 130]] by decide +kernel]
  exact head3211_17
theorem block3211_18_0_17 : part kit data 2 1 1 [12, 33, 258] (win p32_18 0 17) 59422719417419811786650280675850802648575893503 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_18_17_33 : part kit data 2 1 1 [12, 33, 258] (win p32_18 17 16) 91343590564880337187550833483770428892638801919 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_18Join_0_33 : part kit data 2 1 1 [12, 33, 258] (win p32_18 0 33) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=17) (m:=16) block3211_18_0_17 block3211_18_17_33 (by decide +kernel)
theorem head3211_18 : [[12, 33, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_18) (n:=33) (by decide +kernel) block3211_18Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_18Unit : (win reps3 18 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 18 1 = [[12, 33, 258]] by decide +kernel]
  exact head3211_18
theorem block3211_19_0_17 : part kit data 2 1 1 [12, 48, 129] (win p32_19 0 17) 50215337529993757267251522000456244393188261887 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_19_17_33 : part kit data 2 1 1 [12, 48, 129] (win p32_19 17 16) 45432691304809519571078820455961211318725468031 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_19Join_0_33 : part kit data 2 1 1 [12, 48, 129] (win p32_19 0 33) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=17) (m:=16) block3211_19_0_17 block3211_19_17_33 (by decide +kernel)
theorem head3211_19 : [[12, 48, 129]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_19) (n:=33) (by decide +kernel) block3211_19Join_0_33) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_19Unit : (win reps3 19 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 19 1 = [[12, 48, 129]] by decide +kernel]
  exact head3211_19

end EFL13M33Three.QuadNine.OddFour.Tables.Y9

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y9
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_20_0_17 : part kit data 2 1 1 [12, 48, 257] (win p32_20 0 17) 85356015134963744352739011727095243340653708799 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_20_17_29 : part kit data 2 1 1 [12, 48, 257] (win p32_20 17 12) 10656060409042056469934152018096475997517987837 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_20Join_0_29 : part kit data 2 1 1 [12, 48, 257] (win p32_20 0 29) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=17) (m:=12) block3211_20_0_17 block3211_20_17_29 (by decide +kernel)
theorem head3211_20 : [[12, 48, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_20) (n:=29) (by decide +kernel) block3211_20Join_0_29) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_20Unit : (win reps3 20 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 20 1 = [[12, 48, 257]] by decide +kernel]
  exact head3211_20
theorem block3211_21_0_17 : part kit data 2 1 1 [12, 129, 258] (win p32_21 0 17) 31262317644818728264240824062451904951372218367 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_21_17_33 : part kit data 2 1 1 [12, 129, 258] (win p32_21 17 16) 59577221633732080439958434439240265242565220279 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_21_33_37 : part kit data 2 1 1 [12, 129, 258] (win p32_21 33 4) 5009894642097760299954840905446451878493176375 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_21Join_17_37 : part kit data 2 1 1 [12, 129, 258] (win p32_21 17 20) 62435027626291774200591613147300429106689955767 = true :=
  splitPart (i:=17) (n:=16) (m:=4) block3211_21_17_33 block3211_21_33_37 (by decide +kernel)
theorem block3211_21Join_0_37 : part kit data 2 1 1 [12, 129, 258] (win p32_21 0 37) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=17) (m:=20) block3211_21_0_17 block3211_21Join_17_37 (by decide +kernel)
theorem head3211_21 : [[12, 129, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_21) (n:=37) (by decide +kernel) block3211_21Join_0_37) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_21Unit : (win reps3 21 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 21 1 = [[12, 129, 258]] by decide +kernel]
  exact head3211_21
theorem block3211_22_0_17 : part kit data 2 1 1 [33, 66, 132] (win p32_22 0 17) 58429845294026235545850233001628893702029697006 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_22_17_35 : part kit data 2 1 1 [33, 66, 132] (win p32_22 17 18) 42905236520008946588753391838976001724846680063 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_22_35_36 : part kit data 2 1 1 [33, 66, 132] (win p32_22 35 1) 12846013244927035571533353951681690916085563524 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_22Join_17_36 : part kit data 2 1 1 [33, 66, 132] (win p32_22 17 19) 44332484212714906469811678989017117578640730111 = true :=
  splitPart (i:=17) (n:=18) (m:=1) block3211_22_17_35 block3211_22_35_36 (by decide +kernel)
theorem block3211_22Join_0_36 : part kit data 2 1 1 [33, 66, 132] (win p32_22 0 36) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=17) (m:=19) block3211_22_0_17 block3211_22Join_17_36 (by decide +kernel)
theorem head3211_22 : [[33, 66, 132]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_22) (n:=36) (by decide +kernel) block3211_22Join_0_36) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_22Unit : (win reps3 22 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 22 1 = [[33, 66, 132]] by decide +kernel]
  exact head3211_22
theorem block3211_23_0_17 : part kit data 2 1 1 [33, 68, 136] (win p32_23 0 17) 70575912340697570450977133607251219961937360895 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_23_17_33 : part kit data 2 1 1 [33, 68, 136] (win p32_23 17 16) 32914972762199278262621053361748136021208641470 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_23_33_34 : part kit data 2 1 1 [33, 68, 136] (win p32_23 33 1) 12313495841026885557025310512233159108818108452 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_23Join_17_34 : part kit data 2 1 1 [33, 68, 136] (win p32_23 17 17) 45225681010075636318721944020037672551218196414 = true :=
  splitPart (i:=17) (n:=16) (m:=1) block3211_23_17_33 block3211_23_33_34 (by decide +kernel)
theorem block3211_23Join_0_34 : part kit data 2 1 1 [33, 68, 136] (win p32_23 0 34) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=17) (m:=17) block3211_23_0_17 block3211_23Join_17_34 (by decide +kernel)
theorem head3211_23 : [[33, 68, 136]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_23) (n:=34) (by decide +kernel) block3211_23Join_0_34) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_23Unit : (win reps3 23 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 23 1 = [[33, 68, 136]] by decide +kernel]
  exact head3211_23
theorem block3211_24_0_17 : part kit data 2 1 1 [33, 68, 258] (win p32_24 0 17) 59854533142531431885537399307135864022358677503 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_24_17_35 : part kit data 2 1 1 [33, 68, 258] (win p32_24 17 18) 90736150921037517321495663576614967431785283583 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_24Join_0_35 : part kit data 2 1 1 [33, 68, 258] (win p32_24 0 35) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=17) (m:=18) block3211_24_0_17 block3211_24_17_35 (by decide +kernel)
theorem head3211_24 : [[33, 68, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_24) (n:=35) (by decide +kernel) block3211_24Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_24Unit : (win reps3 24 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 24 1 = [[33, 68, 258]] by decide +kernel]
  exact head3211_24

end EFL13M33Three.QuadNine.OddFour.Tables.Y9

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y9
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_25_0_18 : part kit data 2 1 1 [33, 80, 136] (win p32_25 0 18) 71350583107528573421755033314661255082003128191 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_25_18_32 : part kit data 2 1 1 [33, 80, 136] (win p32_25 18 14) 89527691056626955115194027176681660755524532223 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_25Join_0_32 : part kit data 2 1 1 [33, 80, 136] (win p32_25 0 32) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=18) (m:=14) block3211_25_0_18 block3211_25_18_32 (by decide +kernel)
theorem head3211_25 : [[33, 80, 136]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_25) (n:=32) (by decide +kernel) block3211_25Join_0_32) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_25Unit : (win reps3 25 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 25 1 = [[33, 80, 136]] by decide +kernel]
  exact head3211_25
theorem block3211_26_0_16 : part kit data 2 1 1 [33, 80, 258] (win p32_26 0 16) 91318977313432080197786018077744853372232507391 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_26_16_32 : part kit data 2 1 1 [33, 80, 258] (win p32_26 16 16) 62435894819124080823707974625483818881406330879 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_26_32_35 : part kit data 2 1 1 [33, 80, 258] (win p32_26 32 3) 58071761512293422539281433074310525427032608469 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_26Join_16_35 : part kit data 2 1 1 [33, 80, 258] (win p32_26 16 19) 62436504945407970388237375260649625874287423487 = true :=
  splitPart (i:=16) (n:=16) (m:=3) block3211_26_16_32 block3211_26_32_35 (by decide +kernel)
theorem block3211_26Join_0_35 : part kit data 2 1 1 [33, 80, 258] (win p32_26 0 35) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=16) (m:=19) block3211_26_0_16 block3211_26Join_16_35 (by decide +kernel)
theorem head3211_26 : [[33, 80, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_26) (n:=35) (by decide +kernel) block3211_26Join_0_35) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_26Unit : (win reps3 26 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 26 1 = [[33, 80, 258]] by decide +kernel]
  exact head3211_26
theorem block3211_27_0_18 : part kit data 2 1 1 [40, 68, 257] (win p32_27 0 18) 32737454465385372059831570358717892359427063807 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_27_18_28 : part kit data 2 1 1 [40, 68, 257] (win p32_27 18 10) 84674795804224766264732314743996883104930910142 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_27Join_0_28 : part kit data 2 1 1 [40, 68, 257] (win p32_27 0 28) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=18) (m:=10) block3211_27_0_18 block3211_27_18_28 (by decide +kernel)
theorem head3211_27 : [[40, 68, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_27) (n:=28) (by decide +kernel) block3211_27Join_0_28) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_27Unit : (win reps3 27 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 27 1 = [[40, 68, 257]] by decide +kernel]
  exact head3211_27
theorem block3211_28_0_17 : part kit data 2 1 1 [40, 80, 132] (win p32_28 0 17) 42813225890637530896465604364959189672327643135 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_28_17_25 : part kit data 2 1 1 [40, 80, 132] (win p32_28 17 8) 66126230401483893665645275278339739305563256315 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_28Join_0_25 : part kit data 2 1 1 [40, 80, 132] (win p32_28 0 25) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=17) (m:=8) block3211_28_0_17 block3211_28_17_25 (by decide +kernel)
theorem head3211_28 : [[40, 80, 132]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_28) (n:=25) (by decide +kernel) block3211_28Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_28Unit : (win reps3 28 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 28 1 = [[40, 80, 132]] by decide +kernel]
  exact head3211_28
theorem block3211_29_0_17 : part kit data 2 1 1 [40, 80, 257] (win p32_29 0 17) 22118531471261903867488042595861795328567017471 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_29_17_31 : part kit data 2 1 1 [40, 80, 257] (win p32_29 17 14) 91332679523149141298973834943256288184208060415 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_29Join_0_31 : part kit data 2 1 1 [40, 80, 257] (win p32_29 0 31) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=17) (m:=14) block3211_29_0_17 block3211_29_17_31 (by decide +kernel)
theorem head3211_29 : [[40, 80, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_29) (n:=31) (by decide +kernel) block3211_29Join_0_31) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_29Unit : (win reps3 29 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 29 1 = [[40, 80, 257]] by decide +kernel]
  exact head3211_29

end EFL13M33Three.QuadNine.OddFour.Tables.Y9

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y9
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
theorem book3211Join_7_9 : (win reps3 7 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=7) (n:=1) (m:=1) head3211_7Unit head3211_8Unit
theorem book3211Join_9_11 : (win reps3 9 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=9) (n:=1) (m:=1) head3211_9Unit head3211_10Unit
theorem book3211Join_7_11 : (win reps3 7 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=7) (n:=2) (m:=2) book3211Join_7_9 book3211Join_9_11
theorem book3211Join_11_13 : (win reps3 11 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=11) (n:=1) (m:=1) head3211_11Unit head3211_12Unit
theorem book3211Join_13_15 : (win reps3 13 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=13) (n:=1) (m:=1) head3211_13Unit head3211_14Unit
theorem book3211Join_11_15 : (win reps3 11 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=11) (n:=2) (m:=2) book3211Join_11_13 book3211Join_13_15
theorem book3211Join_7_15 : (win reps3 7 8).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=7) (n:=4) (m:=4) book3211Join_7_11 book3211Join_11_15
theorem book3211Join_0_15 : (win reps3 0 15).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=7) (m:=8) book3211Join_0_7 book3211Join_7_15
theorem book3211Join_16_18 : (win reps3 16 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=16) (n:=1) (m:=1) head3211_16Unit head3211_17Unit
theorem book3211Join_15_18 : (win reps3 15 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=15) (n:=1) (m:=2) head3211_15Unit book3211Join_16_18
theorem book3211Join_18_20 : (win reps3 18 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=18) (n:=1) (m:=1) head3211_18Unit head3211_19Unit
theorem book3211Join_20_22 : (win reps3 20 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=20) (n:=1) (m:=1) head3211_20Unit head3211_21Unit
theorem book3211Join_18_22 : (win reps3 18 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=18) (n:=2) (m:=2) book3211Join_18_20 book3211Join_20_22
theorem book3211Join_15_22 : (win reps3 15 7).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=15) (n:=3) (m:=4) book3211Join_15_18 book3211Join_18_22
theorem book3211Join_22_24 : (win reps3 22 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=22) (n:=1) (m:=1) head3211_22Unit head3211_23Unit
theorem book3211Join_24_26 : (win reps3 24 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=24) (n:=1) (m:=1) head3211_24Unit head3211_25Unit
theorem book3211Join_22_26 : (win reps3 22 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=22) (n:=2) (m:=2) book3211Join_22_24 book3211Join_24_26
theorem book3211Join_26_28 : (win reps3 26 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=26) (n:=1) (m:=1) head3211_26Unit head3211_27Unit
theorem book3211Join_28_30 : (win reps3 28 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=28) (n:=1) (m:=1) head3211_28Unit head3211_29Unit
theorem book3211Join_26_30 : (win reps3 26 4).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=26) (n:=2) (m:=2) book3211Join_26_28 book3211Join_28_30
theorem book3211Join_22_30 : (win reps3 22 8).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=22) (n:=4) (m:=4) book3211Join_22_26 book3211Join_26_30
theorem book3211Join_15_30 : (win reps3 15 15).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=15) (n:=7) (m:=8) book3211Join_15_22 book3211Join_22_30
theorem book3211Join_0_30 : (win reps3 0 30).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=15) (m:=15) book3211Join_0_15 book3211Join_15_30
theorem book3211 : (kit.heads 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  endAll (xs:=reps3) (n:=30) (by decide +kernel) book3211Join_0_30

end EFL13M33Three.QuadNine.OddFour.Tables.Y9

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y9
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_0_0_14 : part kit data 2 2 1 [3, 12] (win p22_0 0 14) 43161664504117012016456489842205037679186280447 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_0_14_20 : part kit data 2 2 1 [3, 12] (win p22_0 14 6) 48182231385238556749690861744525638482207440903 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_0Join_0_20 : part kit data 2 2 1 [3, 12] (win p22_0 0 20) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=14) (m:=6) block2221_0_0_14 block2221_0_14_20 (by decide +kernel)
theorem head2221_0 : [[3, 12]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_0) (n:=20) (by decide +kernel) block2221_0Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_0Unit : (win reps2 0 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 0 1 = [[3, 12]] by decide +kernel]
  exact head2221_0
theorem block2221_1_0_12 : part kit data 2 2 1 [3, 40] (win p22_1 0 12) 85275213715291109438393051678214326156487782143 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_1_12_20 : part kit data 2 2 1 [3, 40] (win p22_1 12 8) 6360116371583365392027384376174062638171992543 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_1Join_0_20 : part kit data 2 2 1 [3, 40] (win p22_1 0 20) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=12) (m:=8) block2221_1_0_12 block2221_1_12_20 (by decide +kernel)
theorem head2221_1 : [[3, 40]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_1) (n:=20) (by decide +kernel) block2221_1Join_0_20) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_1Unit : (win reps2 1 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 1 1 = [[3, 40]] by decide +kernel]
  exact head2221_1
theorem block2221_2_0_11 : part kit data 2 2 1 [5, 10] (win p22_2 0 11) 53016420011931963968297463210141435524753581854 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_2_11_21 : part kit data 2 2 1 [5, 10] (win p22_2 11 10) 38333051066360912611233266241766292646450257919 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_2Join_0_21 : part kit data 2 2 1 [5, 10] (win p22_2 0 21) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=11) (m:=10) block2221_2_0_11 block2221_2_11_21 (by decide +kernel)
theorem head2221_2 : [[5, 10]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_2) (n:=21) (by decide +kernel) block2221_2Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_2Unit : (win reps2 2 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 2 1 = [[5, 10]] by decide +kernel]
  exact head2221_2
theorem block2221_3_0_12 : part kit data 2 2 1 [5, 24] (win p22_3 0 12) 5591788761947223729835464374097034354521407463 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_3_12_21 : part kit data 2 2 1 [5, 24] (win p22_3 12 9) 85755373838598077697408250616644191538272729374 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_3Join_0_21 : part kit data 2 2 1 [5, 24] (win p22_3 0 21) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=12) (m:=9) block2221_3_0_12 block2221_3_12_21 (by decide +kernel)
theorem head2221_3 : [[5, 24]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_3) (n:=21) (by decide +kernel) block2221_3Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_3Unit : (win reps2 3 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 3 1 = [[5, 24]] by decide +kernel]
  exact head2221_3
theorem block2221_4_0_12 : part kit data 2 2 1 [5, 34] (win p22_4 0 12) 35800680319523434676988399838292950367311198175 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_4_12_21 : part kit data 2 2 1 [5, 34] (win p22_4 12 9) 55632549437018267468492611510815536640374602175 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_4Join_0_21 : part kit data 2 2 1 [5, 34] (win p22_4 0 21) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=12) (m:=9) block2221_4_0_12 block2221_4_12_21 (by decide +kernel)
theorem head2221_4 : [[5, 34]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_4) (n:=21) (by decide +kernel) block2221_4Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_4Unit : (win reps2 4 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 4 1 = [[5, 34]] by decide +kernel]
  exact head2221_4
theorem block2221_5_0_12 : part kit data 2 2 1 [5, 40] (win p22_5 0 12) 6162294041871438609283731152930852698069663487 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_5_12_22 : part kit data 2 2 1 [5, 40] (win p22_5 12 10) 85181732516328475960975503613847617678021195070 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_5Join_0_22 : part kit data 2 2 1 [5, 40] (win p22_5 0 22) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=12) (m:=10) block2221_5_0_12 block2221_5_12_22 (by decide +kernel)
theorem head2221_5 : [[5, 40]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_5) (n:=22) (by decide +kernel) block2221_5Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_5Unit : (win reps2 5 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 5 1 = [[5, 40]] by decide +kernel]
  exact head2221_5
theorem block2221_6_0_12 : part kit data 2 2 1 [5, 66] (win p22_6 0 12) 46395868784825209983019671049375504130045302391 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6_12_24 : part kit data 2 2 1 [5, 66] (win p22_6 12 12) 44951293815408572268353029232841107210959187935 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6Join_0_24 : part kit data 2 2 1 [5, 66] (win p22_6 0 24) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=12) (m:=12) block2221_6_0_12 block2221_6_12_24 (by decide +kernel)
theorem head2221_6 : [[5, 66]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_6) (n:=24) (by decide +kernel) block2221_6Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_6Unit : (win reps2 6 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 6 1 = [[5, 66]] by decide +kernel]
  exact head2221_6
theorem block2221_7_0_12 : part kit data 2 2 1 [5, 80] (win p22_7 0 12) 16409944768107923256389100385279016217343942270 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_7_12_21 : part kit data 2 2 1 [5, 80] (win p22_7 12 9) 75156915399983244752968974951360571898877278207 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_7Join_0_21 : part kit data 2 2 1 [5, 80] (win p22_7 0 21) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=12) (m:=9) block2221_7_0_12 block2221_7_12_21 (by decide +kernel)
theorem head2221_7 : [[5, 80]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_7) (n:=21) (by decide +kernel) block2221_7Join_0_21) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_7Unit : (win reps2 7 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 7 1 = [[5, 80]] by decide +kernel]
  exact head2221_7

end EFL13M33Three.QuadNine.OddFour.Tables.Y9
