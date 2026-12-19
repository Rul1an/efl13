module
public import EFL13.M33Three.LeafCrossTwelve
public import EFL13.M33Three.Cross54Rect40
public import EFL13.M33Three.Cross54Rect41
public import EFL13.M33Three.Cross54Rect42
public import EFL13.M33Three.Cross54Rect43
public import EFL13.M33Three.Cross54Rect44
public import EFL13.M33Three.Cross54Rect45
public import EFL13.M33Three.Cross54Rect46
public import EFL13.M33Three.Cross54Rect47
public import EFL13.M33Three.Cross54Rect48
public import EFL13.M33Three.Cross54Rect49
@[expose] public section

namespace EFL13M33Three.Cross.Grid.Frame
set_option maxHeartbeats 0
theorem fit54_40 : Cert 4 3 [1027, 1036, 49, 448] := ⟨_,_,Rect40.valid,by decide +kernel⟩
theorem fit54_41 : Cert 4 3 [1029, 1034, 19, 224] := ⟨_,_,Rect41.valid,by decide +kernel⟩
theorem fit54_42 : Cert 4 3 [1029, 1034, 19, 100] := ⟨_,_,Rect42.valid,by decide +kernel⟩
theorem fit54_43 : Cert 4 3 [1029, 1034, 19, 44] := ⟨_,_,Rect43.valid,by decide +kernel⟩
theorem fit54_44 : Cert 4 3 [1029, 1034, 19, 28] := ⟨_,_,Rect44.valid,by decide +kernel⟩
theorem fit54_45 : Cert 4 3 [1029, 1042, 11, 44] := ⟨_,_,Rect45.valid,by decide +kernel⟩
theorem fit54_46 : Cert 4 3 [1033, 1042, 7, 100] := ⟨_,_,Rect46.valid,by decide +kernel⟩
theorem fit54_47 : Cert 4 3 [1027, 1036, 49, 194] := ⟨_,_,Rect47.valid,by decide +kernel⟩
theorem fit54_48 : Cert 4 3 [1027, 1048, 37, 70] := ⟨_,_,Rect48.valid,by decide +kernel⟩
theorem fit54_49 : Cert 4 3 [1027, 1036, 21, 38] := ⟨_,_,Rect49.valid,by decide +kernel⟩
theorem block54_4 : ∀ t ∈ catalog4, Cert 4 3 t := by
  intro t h
  unfold catalog4 at h
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_40
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_41
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_42
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_43
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_44
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_45
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_46
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_47
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_48
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_49
  simp at h
end EFL13M33Three.Cross.Grid.Frame
