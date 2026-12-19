module
public import EFL13.M33Three.LeafCrossCover
public import EFL13.M33Three.Cross44Grid00
public import EFL13.M33Three.Cross44Grid01
public import EFL13.M33Three.Cross44Grid02
public import EFL13.M33Three.Cross44Grid03
public import EFL13.M33Three.Cross44Grid04
public import EFL13.M33Three.Cross44Grid05
public import EFL13.M33Three.Cross44Grid06
public import EFL13.M33Three.Cross44Grid07
public import EFL13.M33Three.Cross44Grid08
public import EFL13.M33Three.Cross44Grid09
@[expose] public section

namespace EFL13M33Three.Cross.Grid.Frame
def catalog0 : List (List Nat) := [[7, 25, 98, 896], [11, 21, 38, 448], [11, 21, 38, 200], [11, 21, 38, 88], [11, 21, 38, 56], [7, 25, 98, 388], [7, 25, 42, 76], [11, 21, 98, 388], [19, 37, 74, 140], [11, 21, 38, 196]]
set_option maxHeartbeats 0
theorem at00 : Certified [7, 25, 98, 896] := ⟨_,_,Shape00.valid,by decide +kernel⟩
theorem at01 : Certified [11, 21, 38, 448] := ⟨_,_,Shape01.valid,by decide +kernel⟩
theorem at02 : Certified [11, 21, 38, 200] := ⟨_,_,Shape02.valid,by decide +kernel⟩
theorem at03 : Certified [11, 21, 38, 88] := ⟨_,_,Shape03.valid,by decide +kernel⟩
theorem at04 : Certified [11, 21, 38, 56] := ⟨_,_,Shape04.valid,by decide +kernel⟩
theorem at05 : Certified [7, 25, 98, 388] := ⟨_,_,Shape05.valid,by decide +kernel⟩
theorem at06 : Certified [7, 25, 42, 76] := ⟨_,_,Shape06.valid,by decide +kernel⟩
theorem at07 : Certified [11, 21, 98, 388] := ⟨_,_,Shape07.valid,by decide +kernel⟩
theorem at08 : Certified [19, 37, 74, 140] := ⟨_,_,Shape08.valid,by decide +kernel⟩
theorem at09 : Certified [11, 21, 38, 196] := ⟨_,_,Shape09.valid,by decide +kernel⟩
theorem batch0 : ∀ t ∈ catalog0, Certified t := by
  intro t h
  unfold catalog0 at h
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at00
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at01
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at02
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at03
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at04
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at05
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at06
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at07
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at08
  rcases List.mem_cons.mp h with e|h
  · subst t; exact at09
  simp at h
end EFL13M33Three.Cross.Grid.Frame
