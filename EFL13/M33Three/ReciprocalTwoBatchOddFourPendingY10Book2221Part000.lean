module
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Data
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Bundle
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y10
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_0_0_7 : part kit data 2 2 1 [5, 10] (win p22_0 0 7) 45688674864690605349856026804495112516128741631 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_0_7_14 : part kit data 2 2 1 [5, 10] (win p22_0 7 7) 45672002559982090271366368921332938025411536645 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_0_14_21 : part kit data 2 2 1 [5, 10] (win p22_0 14 7) 47100222014057384295627947347840093880344641569 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_0_21_29 : part kit data 2 2 1 [5, 10] (win p22_0 21 8) 44601491773030054999602899687408192616136705 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_0_29_37 : part kit data 2 2 1 [5, 10] (win p22_0 29 8) 892225816317681187408671827703706972781019137 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_0_37_45 : part kit data 2 2 1 [5, 10] (win p22_0 37 8) 71814672304424077932356314570502885920116572193 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_0_45_53 : part kit data 2 2 1 [5, 10] (win p22_0 45 8) 5732772789279929317707993518957092984363944193 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_0_53_59 : part kit data 2 2 1 [5, 10] (win p22_0 53 6) 11420796432498615407000873264671394710530822145 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_0Join_0_14 : part kit data 2 2 1 [5, 10] (win p22_0 0 14) 45688729480010496487295583047469049069116588031 = true :=
  splitPart (i:=0) (n:=7) (m:=7) block2221_0_0_7 block2221_0_7_14 (by decide +kernel)
theorem block2221_0Join_14_29 : part kit data 2 2 1 [5, 10] (win p22_0 14 15) 47144823505830414350627550247527502072960778273 = true :=
  splitPart (i:=14) (n:=7) (m:=8) block2221_0_14_21 block2221_0_21_29 (by decide +kernel)
theorem block2221_0Join_0_29 : part kit data 2 2 1 [5, 10] (win p22_0 0 29) 47161626819250194644057982272612689115833434111 = true :=
  splitPart (i:=0) (n:=14) (m:=15) block2221_0Join_0_14 block2221_0Join_14_29 (by decide +kernel)
theorem block2221_0Join_29_45 : part kit data 2 2 1 [5, 10] (win p22_0 29 16) 72706898120741110082657669544753026580856438817 = true :=
  splitPart (i:=29) (n:=8) (m:=8) block2221_0_29_37 block2221_0_37_45 (by decide +kernel)
theorem block2221_0Join_45_59 : part kit data 2 2 1 [5, 10] (win p22_0 45 14) 17153569200510896792150212817167574730409253121 = true :=
  splitPart (i:=45) (n:=8) (m:=6) block2221_0_45_53 block2221_0_53_59 (by decide +kernel)
theorem block2221_0Join_29_59 : part kit data 2 2 1 [5, 10] (win p22_0 29 30) 89860445543180523932270340627374366993976400161 = true :=
  splitPart (i:=29) (n:=16) (m:=14) block2221_0Join_29_45 block2221_0Join_45_59 (by decide +kernel)
theorem block2221_0Join_0_59 : part kit data 2 2 1 [5, 10] (win p22_0 0 59) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=29) (m:=30) block2221_0Join_0_29 block2221_0Join_29_59 (by decide +kernel)
theorem head2221_0 : [[5, 10]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_0) (n:=59) (by decide +kernel) block2221_0Join_0_59) (by decide +kernel) (fullFast (by decide +kernel))
theorem head2221_0Unit : (win reps2 0 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 0 1 = [[5, 10]] by decide +kernel]
  exact head2221_0
theorem block2221_1_0_7 : part kit data 2 2 1 [5, 18] (win p22_1 0 7) 21778071482945018261160248874041113581823 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_1_7_14 : part kit data 2 2 1 [5, 18] (win p22_1 7 7) 47188551107198282947032486557404373504525330178 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_1_14_22 : part kit data 2 2 1 [5, 18] (win p22_1 14 8) 11418330006913650095102335742135857051462008834 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_1_22_30 : part kit data 2 2 1 [5, 18] (win p22_1 22 8) 2854544386405108377799209254822768820315227018 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_1_30_38 : part kit data 2 2 1 [5, 18] (win p22_1 30 8) 45853130636320831335612269202859607969178323010 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_1_38_46 : part kit data 2 2 1 [5, 18] (win p22_1 38 8) 35628925613393906324087642948632847522463750 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_1_46_54 : part kit data 2 2 1 [5, 18] (win p22_1 46 8) 28954735406716084836169917687815917485990871562 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_1_54_55 : part kit data 2 2 1 [5, 18] (win p22_1 54 1) 46385550012943696134394294302256497111792091522 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_1Join_0_14 : part kit data 2 2 1 [5, 18] (win p22_1 0 14) 47188572885269765892050747717653247545638911999 = true :=
  splitPart (i:=0) (n:=7) (m:=7) block2221_1_0_7 block2221_1_7_14 (by decide +kernel)
theorem block2221_1Join_14_30 : part kit data 2 2 1 [5, 18] (win p22_1 14 16) 14272874393318758472901544996958625871777235850 = true :=
  splitPart (i:=14) (n:=8) (m:=8) block2221_1_14_22 block2221_1_22_30 (by decide +kernel)
theorem block2221_1Join_0_30 : part kit data 2 2 1 [5, 18] (win p22_1 0 30) 61461447278588524364952291522491037653936373759 = true :=
  splitPart (i:=0) (n:=14) (m:=16) block2221_1Join_0_14 block2221_1Join_14_30 (by decide +kernel)
theorem block2221_1Join_30_46 : part kit data 2 2 1 [5, 18] (win p22_1 30 16) 45888759561269611244043898909356337286560614470 = true :=
  splitPart (i:=30) (n:=8) (m:=8) block2221_1_30_38 block2221_1_38_46 (by decide +kernel)
theorem block2221_1Join_46_55 : part kit data 2 2 1 [5, 18] (win p22_1 46 9) 75340285419659780970564211694924509418430137226 = true :=
  splitPart (i:=46) (n:=8) (m:=1) block2221_1_46_54 block2221_1_54_55 (by decide +kernel)
theorem block2221_1Join_30_55 : part kit data 2 2 1 [5, 18] (win p22_1 30 25) 75554331221188859613622105102848583702010661838 = true :=
  splitPart (i:=30) (n:=16) (m:=9) block2221_1Join_30_46 block2221_1Join_46_55 (by decide +kernel)
theorem block2221_1Join_0_55 : part kit data 2 2 1 [5, 18] (win p22_1 0 55) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=30) (m:=25) block2221_1Join_0_30 block2221_1Join_30_55 (by decide +kernel)
theorem head2221_1 : [[5, 18]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_1) (n:=55) (by decide +kernel) block2221_1Join_0_55) (by decide +kernel) (fullFast (by decide +kernel))
theorem head2221_1Unit : (win reps2 1 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 1 1 = [[5, 18]] by decide +kernel]
  exact head2221_1

end EFL13M33Three.QuadNine.OddFour.Tables.Y10
