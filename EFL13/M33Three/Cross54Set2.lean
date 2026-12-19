module
public import EFL13.M33Three.LeafCrossTwelve
public import EFL13.M33Three.Cross54Rect20
public import EFL13.M33Three.Cross54Rect21
public import EFL13.M33Three.Cross54Rect22
public import EFL13.M33Three.Cross54Rect23
public import EFL13.M33Three.Cross54Rect24
public import EFL13.M33Three.Cross54Rect25
public import EFL13.M33Three.Cross54Rect26
public import EFL13.M33Three.Cross54Rect27
public import EFL13.M33Three.Cross54Rect28
public import EFL13.M33Three.Cross54Rect29
@[expose] public section

namespace EFL13M33Three.Cross.Grid.Frame
set_option maxHeartbeats 0
theorem fit54_20 : Cert 4 3 [1027, 21, 42, 76] := ⟨_,_,Rect20.valid,by decide +kernel⟩
theorem fit54_21 : Cert 4 3 [1027, 13, 22, 100] := ⟨_,_,Rect21.valid,by decide +kernel⟩
theorem fit54_22 : Cert 4 3 [1029, 11, 50, 448] := ⟨_,_,Rect22.valid,by decide +kernel⟩
theorem fit54_23 : Cert 4 3 [1033, 7, 50, 196] := ⟨_,_,Rect23.valid,by decide +kernel⟩
theorem fit54_24 : Cert 4 3 [1041, 7, 42, 76] := ⟨_,_,Rect24.valid,by decide +kernel⟩
theorem fit54_25 : Cert 4 3 [1033, 7, 26, 44] := ⟨_,_,Rect25.valid,by decide +kernel⟩
theorem fit54_26 : Cert 4 3 [1033, 19, 38, 196] := ⟨_,_,Rect26.valid,by decide +kernel⟩
theorem fit54_27 : Cert 4 3 [1029, 11, 22, 100] := ⟨_,_,Rect27.valid,by decide +kernel⟩
theorem fit54_28 : Cert 4 3 [1029, 25, 98, 386] := ⟨_,_,Rect28.valid,by decide +kernel⟩
theorem fit54_29 : Cert 4 3 [1027, 13, 50, 194] := ⟨_,_,Rect29.valid,by decide +kernel⟩
theorem block54_2 : ∀ t ∈ catalog2, Cert 4 3 t := by
  intro t h
  unfold catalog2 at h
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_20
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_21
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_22
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_23
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_24
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_25
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_26
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_27
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_28
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_29
  simp at h
end EFL13M33Three.Cross.Grid.Frame
