module
public import EFL13.M33Three.LeafCrossTwelve
public import EFL13.M33Three.Cross54Rect00
public import EFL13.M33Three.Cross54Rect01
public import EFL13.M33Three.Cross54Rect02
public import EFL13.M33Three.Cross54Rect03
public import EFL13.M33Three.Cross54Rect04
public import EFL13.M33Three.Cross54Rect05
public import EFL13.M33Three.Cross54Rect06
public import EFL13.M33Three.Cross54Rect07
public import EFL13.M33Three.Cross54Rect08
public import EFL13.M33Three.Cross54Rect09
@[expose] public section

namespace EFL13M33Three.Cross.Grid.Frame
set_option maxHeartbeats 0
theorem fit54_00 : Cert 4 3 [7, 25, 98, 896] := ⟨_,_,Rect00.valid,by decide +kernel⟩
theorem fit54_01 : Cert 4 3 [11, 21, 38, 448] := ⟨_,_,Rect01.valid,by decide +kernel⟩
theorem fit54_02 : Cert 4 3 [11, 21, 38, 200] := ⟨_,_,Rect02.valid,by decide +kernel⟩
theorem fit54_03 : Cert 4 3 [11, 21, 38, 88] := ⟨_,_,Rect03.valid,by decide +kernel⟩
theorem fit54_04 : Cert 4 3 [11, 21, 38, 56] := ⟨_,_,Rect04.valid,by decide +kernel⟩
theorem fit54_05 : Cert 4 3 [7, 25, 98, 388] := ⟨_,_,Rect05.valid,by decide +kernel⟩
theorem fit54_06 : Cert 4 3 [7, 25, 42, 76] := ⟨_,_,Rect06.valid,by decide +kernel⟩
theorem fit54_07 : Cert 4 3 [11, 21, 98, 388] := ⟨_,_,Rect07.valid,by decide +kernel⟩
theorem fit54_08 : Cert 4 3 [19, 37, 74, 140] := ⟨_,_,Rect08.valid,by decide +kernel⟩
theorem fit54_09 : Cert 4 3 [11, 21, 38, 196] := ⟨_,_,Rect09.valid,by decide +kernel⟩
theorem block54_0 : ∀ t ∈ catalog0, Cert 4 3 t := by
  intro t h
  unfold catalog0 at h
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_00
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_01
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_02
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_03
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_04
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_05
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_06
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_07
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_08
  rcases List.mem_cons.mp h with e|h
  · subst t; exact fit54_09
  simp at h
end EFL13M33Three.Cross.Grid.Frame
