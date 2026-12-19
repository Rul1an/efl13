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

theorem block3211_0_0_18 : part kit data 2 1 1 [5, 10, 48] (win p32_0 0 18) 55628946821676753614861705749977405827756064767 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block3211_0_18_34 : part kit data 2 1 1 [5, 10, 48] (win p32_0 18 16) 91206895461551368638257663043145447862007250935 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block3211_0Join_0_34 : part kit data 2 1 1 [5, 10, 48] (win p32_0 0 34) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=18) (m:=16) block3211_0_0_18 block3211_0_18_34 (by decide +kernel)
theorem head3211_0 : [[5, 10, 48]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_0) (n:=34) (by decide +kernel) block3211_0Join_0_34) (by decide +kernel) (fullFast (by decide +kernel))
theorem head3211_0Unit : (win reps3 0 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 0 1 = [[5, 10, 48]] by decide +kernel]
  exact head3211_0
theorem block3211_1_0_18 : part kit data 2 1 1 [5, 18, 40] (win p32_1 0 18) 89529038996524865093741166071767636896334741503 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block3211_1_18_32 : part kit data 2 1 1 [5, 18, 40] (win p32_1 18 14) 24876462638335149855770527458933417036872097754 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block3211_1Join_0_32 : part kit data 2 1 1 [5, 18, 40] (win p32_1 0 32) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=18) (m:=14) block3211_1_0_18 block3211_1_18_32 (by decide +kernel)
theorem head3211_1 : [[5, 18, 40]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_1) (n:=32) (by decide +kernel) block3211_1Join_0_32) (by decide +kernel) (fullFast (by decide +kernel))
theorem head3211_1Unit : (win reps3 1 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 1 1 = [[5, 18, 40]] by decide +kernel]
  exact head3211_1
theorem block3211_2_0_17 : part kit data 2 1 1 [5, 18, 136] (win p32_2 0 17) 65474203877997964337449165991279156874375593983 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block3211_2_17_36 : part kit data 2 1 1 [5, 18, 136] (win p32_2 17 19) 44512248113653743124550920794727605697748443102 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block3211_2Join_0_36 : part kit data 2 1 1 [5, 18, 136] (win p32_2 0 36) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=17) (m:=19) block3211_2_0_17 block3211_2_17_36 (by decide +kernel)
theorem head3211_2 : [[5, 18, 136]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_2) (n:=36) (by decide +kernel) block3211_2Join_0_36) (by decide +kernel) (fullFast (by decide +kernel))
theorem head3211_2Unit : (win reps3 2 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 2 1 = [[5, 18, 136]] by decide +kernel]
  exact head3211_2
theorem book3211Join_1_3 : (win reps3 1 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head3211_1Unit head3211_2Unit
theorem book3211Join_0_3 : (win reps3 0 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head3211_0Unit book3211Join_1_3
theorem book3211 : (kit.heads 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  endAll (xs:=reps3) (n:=3) (by decide +kernel) book3211Join_0_3

end EFL13M33Three.QuadNine.OddFour.Tables.Y10
