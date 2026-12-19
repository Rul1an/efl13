module
public import EFL13.M33Three.LeafCrossCover
public import EFL13.M33Three.Cross44Grid50
public import EFL13.M33Three.Cross44Grid51
public import EFL13.M33Three.Cross44Grid52
public import EFL13.M33Three.Cross44Grid53
public import EFL13.M33Three.Cross44Grid54
public import EFL13.M33Three.Cross44Grid55
public import EFL13.M33Three.Cross44Grid56
public import EFL13.M33Three.Cross44Grid57
public import EFL13.M33Three.Cross44Grid58
public import EFL13.M33Three.Cross44Grid59
@[expose] public section

namespace EFL13M33Three.Cross.Grid.Frame
def catalog5 : List (List Nat) := [[1029, 1034, 49, 194], [1033, 1042, 37, 70], [1029, 1048, 35, 194], [1029, 1034, 19, 98], [1030, 1048, 97, 385], [1027, 1036, 49, 193], [1027, 1036, 1072, 448], [1027, 1036, 1072, 193], [1029, 1034, 1072, 67], [1033, 1042, 1060, 7]]
set_option maxHeartbeats 0
theorem at50 : Certified [1029, 1034, 49, 194] := ⟨_,_,Shape50.valid,by decide +kernel⟩
theorem at51 : Certified [1033, 1042, 37, 70] := ⟨_,_,Shape51.valid,by decide +kernel⟩
theorem at52 : Certified [1029, 1048, 35, 194] := ⟨_,_,Shape52.valid,by decide +kernel⟩
theorem at53 : Certified [1029, 1034, 19, 98] := ⟨_,_,Shape53.valid,by decide +kernel⟩
theorem at54 : Certified [1030, 1048, 97, 385] := ⟨_,_,Shape54.valid,by decide +kernel⟩
theorem at55 : Certified [1027, 1036, 49, 193] := ⟨_,_,Shape55.valid,by decide +kernel⟩
theorem at56 : Certified [1027, 1036, 1072, 448] := ⟨_,_,Shape56.valid,by decide +kernel⟩
theorem at57 : Certified [1027, 1036, 1072, 193] := ⟨_,_,Shape57.valid,by decide +kernel⟩
theorem at58 : Certified [1029, 1034, 1072, 67] := ⟨_,_,Shape58.valid,by decide +kernel⟩
theorem at59 : Certified [1033, 1042, 1060, 7] := ⟨_,_,Shape59.valid,by decide +kernel⟩
theorem batch5 : ∀ t ∈ catalog5, Certified t := by
  intro t h
  unfold catalog5 at h
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at50
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at51
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at52
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at53
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at54
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at55
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at56
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at57
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at58
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at59
  simp at h
end EFL13M33Three.Cross.Grid.Frame
