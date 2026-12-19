module
public import EFL13.M33Three.LeafCrossTwelve
public import EFL13.M33Three.Cross54Rect30
public import EFL13.M33Three.Cross54Rect31
public import EFL13.M33Three.Cross54Rect32
public import EFL13.M33Three.Cross54Rect33
public import EFL13.M33Three.Cross54Rect34
public import EFL13.M33Three.Cross54Rect35
public import EFL13.M33Three.Cross54Rect36
public import EFL13.M33Three.Cross54Rect37
public import EFL13.M33Three.Cross54Rect38
public import EFL13.M33Three.Cross54Rect39
@[expose] public section

namespace EFL13M33Three.Cross.Grid.Frame
set_option maxHeartbeats 0
theorem fit54_30 : Cert 4 3 [1029, 11, 50, 194] := ⟨_,_,Rect30.valid,by decide +kernel⟩
theorem fit54_31 : Cert 4 3 [1030, 25, 97, 896] := ⟨_,_,Rect31.valid,by decide +kernel⟩
theorem fit54_32 : Cert 4 3 [1036, 19, 97, 386] := ⟨_,_,Rect32.valid,by decide +kernel⟩
theorem fit54_33 : Cert 4 3 [1048, 35, 69, 134] := ⟨_,_,Rect33.valid,by decide +kernel⟩
theorem fit54_34 : Cert 4 3 [1036, 19, 37, 70] := ⟨_,_,Rect34.valid,by decide +kernel⟩
theorem fit54_35 : Cert 4 3 [1030, 11, 49, 194] := ⟨_,_,Rect35.valid,by decide +kernel⟩
theorem fit54_36 : Cert 4 3 [1027, 13, 49, 448] := ⟨_,_,Rect36.valid,by decide +kernel⟩
theorem fit54_37 : Cert 4 3 [1030, 25, 97, 385] := ⟨_,_,Rect37.valid,by decide +kernel⟩
theorem fit54_38 : Cert 4 3 [1027, 13, 49, 193] := ⟨_,_,Rect38.valid,by decide +kernel⟩
theorem fit54_39 : Cert 4 3 [1027, 1036, 112, 896] := ⟨_,_,Rect39.valid,by decide +kernel⟩
theorem block54_3 : ∀ t ∈ catalog3, Cert 4 3 t := by
  intro t h
  unfold catalog3 at h
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_30
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_31
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_32
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_33
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_34
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_35
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_36
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_37
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_38
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_39
  simp at h
end EFL13M33Three.Cross.Grid.Frame
