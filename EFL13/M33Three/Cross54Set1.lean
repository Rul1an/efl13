module
public import EFL13.M33Three.LeafCrossTwelve
public import EFL13.M33Three.Cross54Rect10
public import EFL13.M33Three.Cross54Rect11
public import EFL13.M33Three.Cross54Rect12
public import EFL13.M33Three.Cross54Rect13
public import EFL13.M33Three.Cross54Rect14
public import EFL13.M33Three.Cross54Rect15
public import EFL13.M33Three.Cross54Rect16
public import EFL13.M33Three.Cross54Rect17
public import EFL13.M33Three.Cross54Rect18
public import EFL13.M33Three.Cross54Rect19
@[expose] public section

namespace EFL13M33Three.Cross.Grid.Frame
set_option maxHeartbeats 0
theorem fit54_10 : Cert 4 3 [13, 49, 194, 770] := ⟨_,_,Rect10.valid,by decide +kernel⟩
theorem fit54_11 : Cert 4 3 [7, 25, 98, 386] := ⟨_,_,Rect11.valid,by decide +kernel⟩
theorem fit54_12 : Cert 4 3 [7, 25, 97, 896] := ⟨_,_,Rect12.valid,by decide +kernel⟩
theorem fit54_13 : Cert 4 3 [7, 25, 97, 385] := ⟨_,_,Rect13.valid,by decide +kernel⟩
theorem fit54_14 : Cert 4 3 [1027, 13, 112, 896] := ⟨_,_,Rect14.valid,by decide +kernel⟩
theorem fit54_15 : Cert 4 3 [1027, 13, 50, 448] := ⟨_,_,Rect15.valid,by decide +kernel⟩
theorem fit54_16 : Cert 4 3 [1027, 13, 22, 224] := ⟨_,_,Rect16.valid,by decide +kernel⟩
theorem fit54_17 : Cert 4 3 [1027, 13, 22, 104] := ⟨_,_,Rect17.valid,by decide +kernel⟩
theorem fit54_18 : Cert 4 3 [1027, 13, 22, 56] := ⟨_,_,Rect18.valid,by decide +kernel⟩
theorem fit54_19 : Cert 4 3 [1027, 13, 50, 196] := ⟨_,_,Rect19.valid,by decide +kernel⟩
theorem block54_1 : ∀ t ∈ catalog1, Cert 4 3 t := by
  intro t h
  unfold catalog1 at h
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_10
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_11
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_12
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_13
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_14
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_15
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_16
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_17
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_18
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_19
  simp at h
end EFL13M33Three.Cross.Grid.Frame
