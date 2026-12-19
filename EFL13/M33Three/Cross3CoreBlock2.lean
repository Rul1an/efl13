module
public import EFL13.M33Three.LeafCrossFork
public import EFL13.M33Three.Cross43Core14
public import EFL13.M33Three.Cross43Core15
public import EFL13.M33Three.Cross43Core16
public import EFL13.M33Three.Cross43Core17
public import EFL13.M33Three.Cross43Core18
public import EFL13.M33Three.Cross43Core19
public import EFL13.M33Three.Cross43Core20
@[expose] public section

namespace EFL13M33Three.Cross.Grid.Frame
set_option maxHeartbeats 0
def coreList2 : List (List Nat) := [[1027, 1216, 21, 26, 44, 304], [1027, 1120, 21, 26, 44, 176], [1027, 1104, 21, 26, 44, 176], [1027, 1096, 21, 26, 44, 176], [1089, 1154, 21, 26, 44, 304], [1057, 1090, 21, 26, 44, 176], [1033, 1090, 21, 26, 44, 176]]
theorem fitCore3_14 : Cert 3 2 [1027, 1216, 21, 26, 44, 304] := ⟨_,_,Core14.valid3,by decide +kernel⟩
theorem fitCore3_15 : Cert 3 2 [1027, 1120, 21, 26, 44, 176] := ⟨_,_,Core15.valid3,by decide +kernel⟩
theorem fitCore3_16 : Cert 3 2 [1027, 1104, 21, 26, 44, 176] := ⟨_,_,Core16.valid3,by decide +kernel⟩
theorem fitCore3_17 : Cert 3 2 [1027, 1096, 21, 26, 44, 176] := ⟨_,_,Core17.valid3,by decide +kernel⟩
theorem fitCore3_18 : Cert 3 2 [1089, 1154, 21, 26, 44, 304] := ⟨_,_,Core18.valid3,by decide +kernel⟩
theorem fitCore3_19 : Cert 3 2 [1057, 1090, 21, 26, 44, 176] := ⟨_,_,Core19.valid3,by decide +kernel⟩
theorem fitCore3_20 : Cert 3 2 [1033, 1090, 21, 26, 44, 176] := ⟨_,_,Core20.valid3,by decide +kernel⟩
theorem blockCore2 : ∀ t ∈ coreList2, Cert 3 2 t := by
  intro t h
  unfold coreList2 at h
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_14
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_15
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_16
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_17
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_18
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_19
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_20
  simp at h
end EFL13M33Three.Cross.Grid.Frame
