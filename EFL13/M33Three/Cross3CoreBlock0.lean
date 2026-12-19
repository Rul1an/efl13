module
public import EFL13.M33Three.LeafCrossFork
public import EFL13.M33Three.Cross43Core00
public import EFL13.M33Three.Cross43Core01
public import EFL13.M33Three.Cross43Core02
public import EFL13.M33Three.Cross43Core03
public import EFL13.M33Three.Cross43Core04
public import EFL13.M33Three.Cross43Core05
public import EFL13.M33Three.Cross43Core06
@[expose] public section

namespace EFL13M33Three.Cross.Grid.Frame
set_option maxHeartbeats 0
def coreList0 : List (List Nat) := [[37, 25, 22, 42, 76, 112], [1153, 25, 22, 42, 76, 112], [1089, 25, 22, 42, 76, 112], [1216, 35, 21, 26, 44, 304], [1120, 35, 21, 26, 44, 176], [1096, 35, 21, 26, 44, 176], [1030, 35, 21, 26, 44, 112]]
theorem fitCore3_00 : Cert 3 2 [37, 25, 22, 42, 76, 112] := ⟨_,_,Core00.valid3,by decide +kernel⟩
theorem fitCore3_01 : Cert 3 2 [1153, 25, 22, 42, 76, 112] := ⟨_,_,Core01.valid3,by decide +kernel⟩
theorem fitCore3_02 : Cert 3 2 [1089, 25, 22, 42, 76, 112] := ⟨_,_,Core02.valid3,by decide +kernel⟩
theorem fitCore3_03 : Cert 3 2 [1216, 35, 21, 26, 44, 304] := ⟨_,_,Core03.valid3,by decide +kernel⟩
theorem fitCore3_04 : Cert 3 2 [1120, 35, 21, 26, 44, 176] := ⟨_,_,Core04.valid3,by decide +kernel⟩
theorem fitCore3_05 : Cert 3 2 [1096, 35, 21, 26, 44, 176] := ⟨_,_,Core05.valid3,by decide +kernel⟩
theorem fitCore3_06 : Cert 3 2 [1030, 35, 21, 26, 44, 112] := ⟨_,_,Core06.valid3,by decide +kernel⟩
theorem blockCore0 : ∀ t ∈ coreList0, Cert 3 2 t := by
  intro t h
  unfold coreList0 at h
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_00
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_01
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_02
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_03
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_04
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_05
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_06
  simp at h
end EFL13M33Three.Cross.Grid.Frame
