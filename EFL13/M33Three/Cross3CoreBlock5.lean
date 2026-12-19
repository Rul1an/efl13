module
public import EFL13.M33Three.LeafCrossFork
public import EFL13.M33Three.Cross43Core35
public import EFL13.M33Three.Cross43Core36
public import EFL13.M33Three.Cross43Core37
public import EFL13.M33Three.Cross43Core38
public import EFL13.M33Three.Cross43Core39
public import EFL13.M33Three.Cross43Core40
public import EFL13.M33Three.Cross43Core41
@[expose] public section

namespace EFL13M33Three.Cross.Grid.Frame
set_option maxHeartbeats 0
def coreList5 : List (List Nat) := [[1036, 1120, 11, 21, 38, 56], [1092, 1160, 11, 21, 38, 56], [1048, 1120, 7, 137, 266, 524], [1044, 1120, 7, 137, 266, 524], [1044, 1064, 7, 73, 138, 268], [1042, 1036, 11, 21, 38, 56], [1042, 1060, 7, 73, 138, 268]]
theorem fitCore3_35 : Cert 3 2 [1036, 1120, 11, 21, 38, 56] := ⟨_,_,Core35.valid3,by decide +kernel⟩
theorem fitCore3_36 : Cert 3 2 [1092, 1160, 11, 21, 38, 56] := ⟨_,_,Core36.valid3,by decide +kernel⟩
theorem fitCore3_37 : Cert 3 2 [1048, 1120, 7, 137, 266, 524] := ⟨_,_,Core37.valid3,by decide +kernel⟩
theorem fitCore3_38 : Cert 3 2 [1044, 1120, 7, 137, 266, 524] := ⟨_,_,Core38.valid3,by decide +kernel⟩
theorem fitCore3_39 : Cert 3 2 [1044, 1064, 7, 73, 138, 268] := ⟨_,_,Core39.valid3,by decide +kernel⟩
theorem fitCore3_40 : Cert 3 2 [1042, 1036, 11, 21, 38, 56] := ⟨_,_,Core40.valid3,by decide +kernel⟩
theorem fitCore3_41 : Cert 3 2 [1042, 1060, 7, 73, 138, 268] := ⟨_,_,Core41.valid3,by decide +kernel⟩
theorem blockCore5 : ∀ t ∈ coreList5, Cert 3 2 t := by
  intro t h
  unfold coreList5 at h
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_35
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_36
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_37
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_38
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_39
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_40
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_41
  simp at h
end EFL13M33Three.Cross.Grid.Frame
