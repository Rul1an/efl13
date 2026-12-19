module
public import EFL13.M33Three.LeafCrossCover
public import EFL13.M33Three.Cross44Grid20
public import EFL13.M33Three.Cross44Grid21
public import EFL13.M33Three.Cross44Grid22
public import EFL13.M33Three.Cross44Grid23
public import EFL13.M33Three.Cross44Grid24
public import EFL13.M33Three.Cross44Grid25
public import EFL13.M33Three.Cross44Grid26
public import EFL13.M33Three.Cross44Grid27
public import EFL13.M33Three.Cross44Grid28
public import EFL13.M33Three.Cross44Grid29
@[expose] public section

namespace EFL13M33Three.Cross.Grid.Frame
def catalog2 : List (List Nat) := [[1027, 21, 42, 76], [1027, 13, 22, 100], [1029, 11, 50, 448], [1033, 7, 50, 196], [1041, 7, 42, 76], [1033, 7, 26, 44], [1033, 19, 38, 196], [1029, 11, 22, 100], [1029, 25, 98, 386], [1027, 13, 50, 194]]
set_option maxHeartbeats 0
theorem at20 : Certified [1027, 21, 42, 76] := ⟨_,_,Shape20.valid,by decide +kernel⟩
theorem at21 : Certified [1027, 13, 22, 100] := ⟨_,_,Shape21.valid,by decide +kernel⟩
theorem at22 : Certified [1029, 11, 50, 448] := ⟨_,_,Shape22.valid,by decide +kernel⟩
theorem at23 : Certified [1033, 7, 50, 196] := ⟨_,_,Shape23.valid,by decide +kernel⟩
theorem at24 : Certified [1041, 7, 42, 76] := ⟨_,_,Shape24.valid,by decide +kernel⟩
theorem at25 : Certified [1033, 7, 26, 44] := ⟨_,_,Shape25.valid,by decide +kernel⟩
theorem at26 : Certified [1033, 19, 38, 196] := ⟨_,_,Shape26.valid,by decide +kernel⟩
theorem at27 : Certified [1029, 11, 22, 100] := ⟨_,_,Shape27.valid,by decide +kernel⟩
theorem at28 : Certified [1029, 25, 98, 386] := ⟨_,_,Shape28.valid,by decide +kernel⟩
theorem at29 : Certified [1027, 13, 50, 194] := ⟨_,_,Shape29.valid,by decide +kernel⟩
theorem batch2 : ∀ t ∈ catalog2, Certified t := by
  intro t h
  unfold catalog2 at h
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at20
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at21
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at22
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at23
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at24
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at25
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at26
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at27
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at28
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at29
  simp at h
end EFL13M33Three.Cross.Grid.Frame
