module
public import EFL13.M33Three.LeafCrossTwelve
public import EFL13.M33Three.Cross54Rect50
public import EFL13.M33Three.Cross54Rect51
public import EFL13.M33Three.Cross54Rect52
public import EFL13.M33Three.Cross54Rect53
public import EFL13.M33Three.Cross54Rect54
public import EFL13.M33Three.Cross54Rect55
public import EFL13.M33Three.Cross54Rect56
public import EFL13.M33Three.Cross54Rect57
public import EFL13.M33Three.Cross54Rect58
public import EFL13.M33Three.Cross54Rect59
@[expose] public section

namespace EFL13M33Three.Cross.Grid.Frame
set_option maxHeartbeats 0
theorem fit54_50 : Cert 4 3 [1029, 1034, 49, 194] := ⟨_,_,Rect50.valid,by decide +kernel⟩
theorem fit54_51 : Cert 4 3 [1033, 1042, 37, 70] := ⟨_,_,Rect51.valid,by decide +kernel⟩
theorem fit54_52 : Cert 4 3 [1029, 1048, 35, 194] := ⟨_,_,Rect52.valid,by decide +kernel⟩
theorem fit54_53 : Cert 4 3 [1029, 1034, 19, 98] := ⟨_,_,Rect53.valid,by decide +kernel⟩
theorem fit54_54 : Cert 4 3 [1030, 1048, 97, 385] := ⟨_,_,Rect54.valid,by decide +kernel⟩
theorem fit54_55 : Cert 4 3 [1027, 1036, 49, 193] := ⟨_,_,Rect55.valid,by decide +kernel⟩
theorem fit54_56 : Cert 4 3 [1027, 1036, 1072, 448] := ⟨_,_,Rect56.valid,by decide +kernel⟩
theorem fit54_57 : Cert 4 3 [1027, 1036, 1072, 193] := ⟨_,_,Rect57.valid,by decide +kernel⟩
theorem fit54_58 : Cert 4 3 [1029, 1034, 1072, 67] := ⟨_,_,Rect58.valid,by decide +kernel⟩
theorem fit54_59 : Cert 4 3 [1033, 1042, 1060, 7] := ⟨_,_,Rect59.valid,by decide +kernel⟩
theorem block54_5 : ∀ t ∈ catalog5, Cert 4 3 t := by
  intro t h
  unfold catalog5 at h
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_50
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_51
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_52
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_53
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_54
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_55
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_56
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_57
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_58
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_59
  simp at h
end EFL13M33Three.Cross.Grid.Frame
