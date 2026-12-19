module
public import EFL13.M33Three.LeafCrossFork
public import EFL13.M33Three.Cross43Core28
public import EFL13.M33Three.Cross43Core29
public import EFL13.M33Three.Cross43Core30
public import EFL13.M33Three.Cross43Core31
public import EFL13.M33Three.Cross43Core32
public import EFL13.M33Three.Cross43Core33
public import EFL13.M33Three.Cross43Core34
@[expose] public section

namespace EFL13M33Three.Cross.Grid.Frame
set_option maxHeartbeats 0
def coreList4 : List (List Nat) := [[1029, 1064, 19, 14, 84, 152], [1057, 1090, 19, 14, 148, 280], [1033, 1058, 19, 14, 84, 152], [1216, 1792, 11, 21, 38, 56], [1120, 1408, 11, 21, 38, 56], [1104, 1184, 11, 21, 38, 56], [1036, 1216, 11, 21, 38, 56]]
theorem fitCore3_28 : Cert 3 2 [1029, 1064, 19, 14, 84, 152] := ⟨_,_,Core28.valid3,by decide +kernel⟩
theorem fitCore3_29 : Cert 3 2 [1057, 1090, 19, 14, 148, 280] := ⟨_,_,Core29.valid3,by decide +kernel⟩
theorem fitCore3_30 : Cert 3 2 [1033, 1058, 19, 14, 84, 152] := ⟨_,_,Core30.valid3,by decide +kernel⟩
theorem fitCore3_31 : Cert 3 2 [1216, 1792, 11, 21, 38, 56] := ⟨_,_,Core31.valid3,by decide +kernel⟩
theorem fitCore3_32 : Cert 3 2 [1120, 1408, 11, 21, 38, 56] := ⟨_,_,Core32.valid3,by decide +kernel⟩
theorem fitCore3_33 : Cert 3 2 [1104, 1184, 11, 21, 38, 56] := ⟨_,_,Core33.valid3,by decide +kernel⟩
theorem fitCore3_34 : Cert 3 2 [1036, 1216, 11, 21, 38, 56] := ⟨_,_,Core34.valid3,by decide +kernel⟩
theorem blockCore4 : ∀ t ∈ coreList4, Cert 3 2 t := by
  intro t h
  unfold coreList4 at h
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_28
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_29
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_30
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_31
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_32
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_33
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_34
  simp at h
end EFL13M33Three.Cross.Grid.Frame
