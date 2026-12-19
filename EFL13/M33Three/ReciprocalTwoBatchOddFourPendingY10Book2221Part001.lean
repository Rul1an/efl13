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

theorem block2221_2_0_7 : part kit data 2 2 1 [5, 48] (win p22_2 0 7) 45671948116132610590180960285562200032431874047 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_2_7_14 : part kit data 2 2 1 [5, 48] (win p22_2 7 7) 78265276698855644849202562947516051746849 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_2_14_22 : part kit data 2 2 1 [5, 48] (win p22_2 14 8) 11512781486979070636352591878943763578503561249 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_2_22_30 : part kit data 2 2 1 [5, 48] (win p22_2 22 8) 46040005615293704075495895857248047362375418400 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_2_30_38 : part kit data 2 2 1 [5, 48] (win p22_2 30 8) 178427761628508415840477467443189714358632484 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_2_38_45 : part kit data 2 2 1 [5, 48] (win p22_2 38 7) 45320213279059258554691041605838944082067488 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_2_45_52 : part kit data 2 2 1 [5, 48] (win p22_2 45 7) 5733229764385003259540381196186266136425267744 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_2_52_61 : part kit data 2 2 1 [5, 48] (win p22_2 52 9) 27834141766326495893643229369940111772763554992 = true := by
  rw [← fastPartEq]
  decide +kernel
theorem block2221_2Join_0_14 : part kit data 2 2 1 [5, 48] (win p22_2 0 14) 45672004603337826505764147832150271915315953663 = true :=
  splitPart (i:=0) (n:=7) (m:=7) block2221_2_0_7 block2221_2_7_14 (by decide +kernel)
theorem block2221_2Join_14_30 : part kit data 2 2 1 [5, 48] (win p22_2 14 16) 57552765324201291771786826080216935307713446433 = true :=
  splitPart (i:=14) (n:=8) (m:=8) block2221_2_14_22 block2221_2_22_30 (by decide +kernel)
theorem block2221_2Join_0_30 : part kit data 2 2 1 [5, 48] (win p22_2 0 30) 57552821982876919143624161233720256849464262655 = true :=
  splitPart (i:=0) (n:=14) (m:=16) block2221_2Join_0_14 block2221_2Join_14_30 (by decide +kernel)
theorem block2221_2Join_30_45 : part kit data 2 2 1 [5, 48] (win p22_2 30 15) 223726196836084731857626774503392475476918308 = true :=
  splitPart (i:=30) (n:=8) (m:=7) block2221_2_30_38 block2221_2_38_45 (by decide +kernel)
theorem block2221_2Join_45_61 : part kit data 2 2 1 [5, 48] (win p22_2 45 16) 33567349752640016213121948910151502276023289520 = true :=
  splitPart (i:=45) (n:=7) (m:=9) block2221_2_45_52 block2221_2_52_61 (by decide +kernel)
theorem block2221_2Join_30_61 : part kit data 2 2 1 [5, 48] (win p22_2 30 31) 33791054171404618002442033950109258568536426164 = true :=
  splitPart (i:=30) (n:=15) (m:=16) block2221_2Join_30_45 block2221_2Join_45_61 (by decide +kernel)
theorem block2221_2Join_0_61 : part kit data 2 2 1 [5, 48] (win p22_2 0 61) 91343852333181432387730302044767688728495783935 = true :=
  splitPart (i:=0) (n:=30) (m:=31) block2221_2Join_0_30 block2221_2Join_30_61 (by decide +kernel)
theorem head2221_2 : [[5, 48]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_2) (n:=61) (by decide +kernel) block2221_2Join_0_61) (by decide +kernel) (fullFast (by decide +kernel))
theorem head2221_2Unit : (win reps2 2 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 2 1 = [[5, 48]] by decide +kernel]
  exact head2221_2

end EFL13M33Three.QuadNine.OddFour.Tables.Y10
