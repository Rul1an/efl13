module
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePendingY0Data
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePendingY0Bundle
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_0_0_11 : part kit data 2 2 1 [9, 18] (win p22_0 0 11) 677204658100300527240621011515223915357 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_0_11_22 : part kit data 2 2 1 [9, 18] (win p22_0 11 11) 343632373481995370754057290278873990811 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_0_22_30 : part kit data 2 2 1 [9, 18] (win p22_0 22 8) 340334302369584554138942997310801560119 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_0Join_11_30 : part kit data 2 2 1 [9, 18] (win p22_0 11 19) 343684307582447377913723177763256911551 = true :=
  splitPart (i:=11) (n:=11) (m:=8) block2221_0_11_22 block2221_0_22_30 (by decide +kernel)
theorem block2221_0Join_0_30 : part kit data 2 2 1 [9, 18] (win p22_0 0 30) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=11) (m:=19) block2221_0_0_11 block2221_0Join_11_30 (by decide +kernel)
theorem head2221_0 : [[9, 18]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_0) (n:=30) (by decide +kernel) block2221_0Join_0_30) (by decide +kernel) (fullFast (by decide +kernel))
theorem head2221_0Unit : (win reps2 0 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 0 1 = [[9, 18]] by decide +kernel]
  exact head2221_0
theorem block2221_1_0_12 : part kit data 2 2 1 [9, 48] (win p22_1 0 12) 673606619820862321170589410979841566719 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_1_12_24 : part kit data 2 2 1 [9, 48] (win p22_1 12 12) 473350988747930830242973854396825024721 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_1_24_26 : part kit data 2 2 1 [9, 48] (win p22_1 24 2) 344436246319464295612051887353380211216 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_1Join_12_26 : part kit data 2 2 1 [9, 48] (win p22_1 12 14) 477504866799577899649139380829680384721 = true :=
  splitPart (i:=12) (n:=12) (m:=2) block2221_1_12_24 block2221_1_24_26 (by decide +kernel)
theorem block2221_1Join_0_26 : part kit data 2 2 1 [9, 48] (win p22_1 0 26) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=12) (m:=14) block2221_1_0_12 block2221_1Join_12_26 (by decide +kernel)
theorem head2221_1 : [[9, 48]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_1) (n:=26) (by decide +kernel) block2221_1Join_0_26) (by decide +kernel) (fullFast (by decide +kernel))
theorem head2221_1Unit : (win reps2 1 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 1 1 = [[9, 48]] by decide +kernel]
  exact head2221_1
theorem block2221_2_0_11 : part kit data 2 2 1 [9, 258] (win p22_2 0 11) 673033527813666705840227856821942378207 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_2_11_23 : part kit data 2 2 1 [9, 258] (win p22_2 11 12) 542534369637925539503041149878370045716 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_2_23_33 : part kit data 2 2 1 [9, 258] (win p22_2 23 10) 602899091965671428153387500259108826672 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_2Join_11_33 : part kit data 2 2 1 [9, 258] (win p22_2 11 22) 635009909399322262382189380543572455220 = true :=
  splitPart (i:=11) (n:=12) (m:=10) block2221_2_11_23 block2221_2_23_33 (by decide +kernel)
theorem block2221_2Join_0_33 : part kit data 2 2 1 [9, 258] (win p22_2 0 33) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=11) (m:=22) block2221_2_0_11 block2221_2Join_11_33 (by decide +kernel)
theorem head2221_2 : [[9, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_2) (n:=33) (by decide +kernel) block2221_2Join_0_33) (by decide +kernel) (fullFast (by decide +kernel))
theorem head2221_2Unit : (win reps2 2 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 2 1 = [[9, 258]] by decide +kernel]
  exact head2221_2
theorem block2221_3_0_12 : part kit data 2 2 1 [48, 192] (win p22_3 0 12) 679147236794046323291269654837083869151 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_3_12_20 : part kit data 2 2 1 [48, 192] (win p22_3 12 8) 456387321667004709835114398851977179680 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_3Join_0_20 : part kit data 2 2 1 [48, 192] (win p22_3 0 20) 680564733841876926926749214863536422911 = true :=
  splitPart (i:=0) (n:=12) (m:=8) block2221_3_0_12 block2221_3_12_20 (by decide +kernel)
theorem head2221_3 : [[48, 192]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_3) (n:=20) (by decide +kernel) block2221_3Join_0_20) (by decide +kernel) (fullFast (by decide +kernel))
theorem head2221_3Unit : (win reps2 3 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 3 1 = [[48, 192]] by decide +kernel]
  exact head2221_3
theorem book2221Join_0_2 : (win reps2 0 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=1) (m:=1) head2221_0Unit head2221_1Unit
theorem book2221Join_2_4 : (win reps2 2 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=2) (n:=1) (m:=1) head2221_2Unit head2221_3Unit
theorem book2221Join_0_4 : (win reps2 0 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=2) (m:=2) book2221Join_0_2 book2221Join_2_4
theorem book2221 : (kit.heads 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  endAll (xs:=reps2) (n:=4) (by decide +kernel) book2221Join_0_4

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY0
