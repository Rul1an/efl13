module
public import EFL13.M33Three.LeafCrossFork
public import EFL13.M33Three.Cross43Core07
public import EFL13.M33Three.Cross43Core08
public import EFL13.M33Three.Cross43Core09
public import EFL13.M33Three.Cross43Core10
public import EFL13.M33Three.Cross43Core11
public import EFL13.M33Three.Cross43Core12
public import EFL13.M33Three.Cross43Core13
@[expose] public section

namespace EFL13M33Three.Cross.Grid.Frame
set_option maxHeartbeats 0
def coreList1 : List (List Nat) := [[1029, 1034, 19, 28, 112, 400], [1029, 1034, 19, 52, 88, 400], [1029, 1042, 11, 44, 200, 776], [1027, 1156, 25, 42, 76, 112], [1027, 1060, 25, 42, 76, 112], [1027, 1036, 49, 82, 148, 280], [1027, 1044, 41, 74, 140, 776]]
theorem fitCore3_07 : Cert 3 2 [1029, 1034, 19, 28, 112, 400] := ⟨_,_,Core07.valid3,by decide +kernel⟩
theorem fitCore3_08 : Cert 3 2 [1029, 1034, 19, 52, 88, 400] := ⟨_,_,Core08.valid3,by decide +kernel⟩
theorem fitCore3_09 : Cert 3 2 [1029, 1042, 11, 44, 200, 776] := ⟨_,_,Core09.valid3,by decide +kernel⟩
theorem fitCore3_10 : Cert 3 2 [1027, 1156, 25, 42, 76, 112] := ⟨_,_,Core10.valid3,by decide +kernel⟩
theorem fitCore3_11 : Cert 3 2 [1027, 1060, 25, 42, 76, 112] := ⟨_,_,Core11.valid3,by decide +kernel⟩
theorem fitCore3_12 : Cert 3 2 [1027, 1036, 49, 82, 148, 280] := ⟨_,_,Core12.valid3,by decide +kernel⟩
theorem fitCore3_13 : Cert 3 2 [1027, 1044, 41, 74, 140, 776] := ⟨_,_,Core13.valid3,by decide +kernel⟩
theorem blockCore1 : ∀ t ∈ coreList1, Cert 3 2 t := by
  intro t h
  unfold coreList1 at h
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_07
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_08
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_09
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_10
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_11
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_12
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fitCore3_13
  simp at h
end EFL13M33Three.Cross.Grid.Frame
