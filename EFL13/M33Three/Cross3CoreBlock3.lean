module
public import EFL13.M33Three.LeafCrossFork
public import EFL13.M33Three.Cross43Core21
public import EFL13.M33Three.Cross43Core22
public import EFL13.M33Three.Cross43Core23
public import EFL13.M33Three.Cross43Core24
public import EFL13.M33Three.Cross43Core25
public import EFL13.M33Three.Cross43Core26
public import EFL13.M33Three.Cross43Core27
@[expose] public section

namespace EFL13M33Three.Cross.Grid.Frame
set_option maxHeartbeats 0
def coreList3 : List (List Nat) := [[1033, 1058, 21, 26, 44, 112], [1033, 1030, 21, 26, 44, 112], [1057, 1216, 19, 14, 276, 536], [1057, 1104, 19, 14, 148, 280], [1033, 1120, 19, 14, 148, 280], [1033, 1072, 19, 14, 84, 152], [1057, 1096, 19, 14, 148, 280]]
theorem fitCore3_21 : Cert 3 2 [1033, 1058, 21, 26, 44, 112] := ⟨_,_,Core21.valid3,by decide +kernel⟩
theorem fitCore3_22 : Cert 3 2 [1033, 1030, 21, 26, 44, 112] := ⟨_,_,Core22.valid3,by decide +kernel⟩
theorem fitCore3_23 : Cert 3 2 [1057, 1216, 19, 14, 276, 536] := ⟨_,_,Core23.valid3,by decide +kernel⟩
theorem fitCore3_24 : Cert 3 2 [1057, 1104, 19, 14, 148, 280] := ⟨_,_,Core24.valid3,by decide +kernel⟩
theorem fitCore3_25 : Cert 3 2 [1033, 1120, 19, 14, 148, 280] := ⟨_,_,Core25.valid3,by decide +kernel⟩
theorem fitCore3_26 : Cert 3 2 [1033, 1072, 19, 14, 84, 152] := ⟨_,_,Core26.valid3,by decide +kernel⟩
theorem fitCore3_27 : Cert 3 2 [1057, 1096, 19, 14, 148, 280] := ⟨_,_,Core27.valid3,by decide +kernel⟩
theorem blockCore3 : ∀ t ∈ coreList3, Cert 3 2 t := by
  intro t h
  unfold coreList3 at h
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_21
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_22
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_23
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_24
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_25
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_26
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_27
  simp at h
end EFL13M33Three.Cross.Grid.Frame
