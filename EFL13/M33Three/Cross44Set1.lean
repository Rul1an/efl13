module
public import EFL13.M33Three.LeafCrossCover
public import EFL13.M33Three.Cross44Grid10
public import EFL13.M33Three.Cross44Grid11
public import EFL13.M33Three.Cross44Grid12
public import EFL13.M33Three.Cross44Grid13
public import EFL13.M33Three.Cross44Grid14
public import EFL13.M33Three.Cross44Grid15
public import EFL13.M33Three.Cross44Grid16
public import EFL13.M33Three.Cross44Grid17
public import EFL13.M33Three.Cross44Grid18
public import EFL13.M33Three.Cross44Grid19
@[expose] public section

namespace EFL13M33Three.Cross.Grid.Frame
def catalog1 : List (List Nat) := [[13, 49, 194, 770], [7, 25, 98, 386], [7, 25, 97, 896], [7, 25, 97, 385], [1027, 13, 112, 896], [1027, 13, 50, 448], [1027, 13, 22, 224], [1027, 13, 22, 104], [1027, 13, 22, 56], [1027, 13, 50, 196]]
set_option maxHeartbeats 0
theorem at10 : Certified [13, 49, 194, 770] := ⟨_,_,Shape10.valid,by decide +kernel⟩
theorem at11 : Certified [7, 25, 98, 386] := ⟨_,_,Shape11.valid,by decide +kernel⟩
theorem at12 : Certified [7, 25, 97, 896] := ⟨_,_,Shape12.valid,by decide +kernel⟩
theorem at13 : Certified [7, 25, 97, 385] := ⟨_,_,Shape13.valid,by decide +kernel⟩
theorem at14 : Certified [1027, 13, 112, 896] := ⟨_,_,Shape14.valid,by decide +kernel⟩
theorem at15 : Certified [1027, 13, 50, 448] := ⟨_,_,Shape15.valid,by decide +kernel⟩
theorem at16 : Certified [1027, 13, 22, 224] := ⟨_,_,Shape16.valid,by decide +kernel⟩
theorem at17 : Certified [1027, 13, 22, 104] := ⟨_,_,Shape17.valid,by decide +kernel⟩
theorem at18 : Certified [1027, 13, 22, 56] := ⟨_,_,Shape18.valid,by decide +kernel⟩
theorem at19 : Certified [1027, 13, 50, 196] := ⟨_,_,Shape19.valid,by decide +kernel⟩
theorem batch1 : ∀ t ∈ catalog1, Certified t := by
  intro t h
  unfold catalog1 at h
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at10
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at11
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at12
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at13
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at14
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at15
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at16
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at17
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at18
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at19
  simp at h
end EFL13M33Three.Cross.Grid.Frame
