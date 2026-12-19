module
public import EFL13.M33Three.LeafCrossCover
public import EFL13.M33Three.Cross44Grid30
public import EFL13.M33Three.Cross44Grid31
public import EFL13.M33Three.Cross44Grid32
public import EFL13.M33Three.Cross44Grid33
public import EFL13.M33Three.Cross44Grid34
public import EFL13.M33Three.Cross44Grid35
public import EFL13.M33Three.Cross44Grid36
public import EFL13.M33Three.Cross44Grid37
public import EFL13.M33Three.Cross44Grid38
public import EFL13.M33Three.Cross44Grid39
@[expose] public section

namespace EFL13M33Three.Cross.Grid.Frame
def catalog3 : List (List Nat) := [[1029, 11, 50, 194], [1030, 25, 97, 896], [1036, 19, 97, 386], [1048, 35, 69, 134], [1036, 19, 37, 70], [1030, 11, 49, 194], [1027, 13, 49, 448], [1030, 25, 97, 385], [1027, 13, 49, 193], [1027, 1036, 112, 896]]
set_option maxHeartbeats 0
theorem at30 : Certified [1029, 11, 50, 194] := ⟨_,_,Shape30.valid,by decide +kernel⟩
theorem at31 : Certified [1030, 25, 97, 896] := ⟨_,_,Shape31.valid,by decide +kernel⟩
theorem at32 : Certified [1036, 19, 97, 386] := ⟨_,_,Shape32.valid,by decide +kernel⟩
theorem at33 : Certified [1048, 35, 69, 134] := ⟨_,_,Shape33.valid,by decide +kernel⟩
theorem at34 : Certified [1036, 19, 37, 70] := ⟨_,_,Shape34.valid,by decide +kernel⟩
theorem at35 : Certified [1030, 11, 49, 194] := ⟨_,_,Shape35.valid,by decide +kernel⟩
theorem at36 : Certified [1027, 13, 49, 448] := ⟨_,_,Shape36.valid,by decide +kernel⟩
theorem at37 : Certified [1030, 25, 97, 385] := ⟨_,_,Shape37.valid,by decide +kernel⟩
theorem at38 : Certified [1027, 13, 49, 193] := ⟨_,_,Shape38.valid,by decide +kernel⟩
theorem at39 : Certified [1027, 1036, 112, 896] := ⟨_,_,Shape39.valid,by decide +kernel⟩
theorem batch3 : ∀ t ∈ catalog3, Certified t := by
  intro t h
  unfold catalog3 at h
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at30
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at31
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at32
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at33
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at34
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at35
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at36
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at37
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at38
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at39
  simp at h
end EFL13M33Three.Cross.Grid.Frame
