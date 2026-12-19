module
public import EFL13.M33Three.LeafCrossCover
public import EFL13.M33Three.Cross44Grid40
public import EFL13.M33Three.Cross44Grid41
public import EFL13.M33Three.Cross44Grid42
public import EFL13.M33Three.Cross44Grid43
public import EFL13.M33Three.Cross44Grid44
public import EFL13.M33Three.Cross44Grid45
public import EFL13.M33Three.Cross44Grid46
public import EFL13.M33Three.Cross44Grid47
public import EFL13.M33Three.Cross44Grid48
public import EFL13.M33Three.Cross44Grid49
@[expose] public section

namespace EFL13M33Three.Cross.Grid.Frame
def catalog4 : List (List Nat) := [[1027, 1036, 49, 448], [1029, 1034, 19, 224], [1029, 1034, 19, 100], [1029, 1034, 19, 44], [1029, 1034, 19, 28], [1029, 1042, 11, 44], [1033, 1042, 7, 100], [1027, 1036, 49, 194], [1027, 1048, 37, 70], [1027, 1036, 21, 38]]
set_option maxHeartbeats 0
theorem at40 : Certified [1027, 1036, 49, 448] := ⟨_,_,Shape40.valid,by decide +kernel⟩
theorem at41 : Certified [1029, 1034, 19, 224] := ⟨_,_,Shape41.valid,by decide +kernel⟩
theorem at42 : Certified [1029, 1034, 19, 100] := ⟨_,_,Shape42.valid,by decide +kernel⟩
theorem at43 : Certified [1029, 1034, 19, 44] := ⟨_,_,Shape43.valid,by decide +kernel⟩
theorem at44 : Certified [1029, 1034, 19, 28] := ⟨_,_,Shape44.valid,by decide +kernel⟩
theorem at45 : Certified [1029, 1042, 11, 44] := ⟨_,_,Shape45.valid,by decide +kernel⟩
theorem at46 : Certified [1033, 1042, 7, 100] := ⟨_,_,Shape46.valid,by decide +kernel⟩
theorem at47 : Certified [1027, 1036, 49, 194] := ⟨_,_,Shape47.valid,by decide +kernel⟩
theorem at48 : Certified [1027, 1048, 37, 70] := ⟨_,_,Shape48.valid,by decide +kernel⟩
theorem at49 : Certified [1027, 1036, 21, 38] := ⟨_,_,Shape49.valid,by decide +kernel⟩
theorem batch4 : ∀ t ∈ catalog4, Certified t := by
  intro t h
  unfold catalog4 at h
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at40
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at41
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at42
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at43
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at44
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at45
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at46
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at47
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at48
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at49
  simp at h
end EFL13M33Three.Cross.Grid.Frame
