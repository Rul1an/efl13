module
public import EFL13.M33Three.LeafCrossFork
public import EFL13.M33Three.Cross3Dual00
public import EFL13.M33Three.Cross3Dual01
public import EFL13.M33Three.Cross3Dual02
public import EFL13.M33Three.Cross3Dual03
public import EFL13.M33Three.Cross3Dual04
public import EFL13.M33Three.Cross3Dual05
public import EFL13.M33Three.Cross3Dual06
public import EFL13.M33Three.Cross3Dual07
public import EFL13.M33Three.Cross3Dual08
public import EFL13.M33Three.Cross3Dual09
@[expose] public section

namespace EFL13M33Three.Cross.Grid.Frame
set_option maxHeartbeats 0
theorem fitDual4_00 : Cert 4 2 [7, 25, 98, 896] := ⟨_,_,Dual00.valid4,by decide +kernel⟩
theorem fitDual3_00 : Cert 3 2 [7, 25, 98, 896] := ⟨_,_,Dual00.valid3,by decide +kernel⟩
theorem fitDual4_01 : Cert 4 2 [11, 21, 38, 448] := ⟨_,_,Dual01.valid4,by decide +kernel⟩
theorem fitDual3_01 : Cert 3 2 [11, 21, 38, 448] := ⟨_,_,Dual01.valid3,by decide +kernel⟩
theorem fitDual4_02 : Cert 4 2 [11, 21, 38, 200] := ⟨_,_,Dual02.valid4,by decide +kernel⟩
theorem fitDual3_02 : Cert 3 2 [11, 21, 38, 200] := ⟨_,_,Dual02.valid3,by decide +kernel⟩
theorem fitDual4_03 : Cert 4 2 [11, 21, 38, 88] := ⟨_,_,Dual03.valid4,by decide +kernel⟩
theorem fitDual3_03 : Cert 3 2 [11, 21, 38, 88] := ⟨_,_,Dual03.valid3,by decide +kernel⟩
theorem fitDual4_04 : Cert 4 2 [11, 21, 38, 56] := ⟨_,_,Dual04.valid4,by decide +kernel⟩
theorem fitDual3_04 : Cert 3 2 [11, 21, 38, 56] := ⟨_,_,Dual04.valid3,by decide +kernel⟩
theorem fitDual4_05 : Cert 4 2 [7, 25, 98, 388] := ⟨_,_,Dual05.valid4,by decide +kernel⟩
theorem fitDual3_05 : Cert 3 2 [7, 25, 98, 388] := ⟨_,_,Dual05.valid3,by decide +kernel⟩
theorem fitDual4_06 : Cert 4 2 [7, 25, 42, 76] := ⟨_,_,Dual06.valid4,by decide +kernel⟩
theorem fitDual3_06 : Cert 3 2 [7, 25, 42, 76] := ⟨_,_,Dual06.valid3,by decide +kernel⟩
theorem fitDual4_07 : Cert 4 2 [11, 21, 98, 388] := ⟨_,_,Dual07.valid4,by decide +kernel⟩
theorem fitDual3_07 : Cert 3 2 [11, 21, 98, 388] := ⟨_,_,Dual07.valid3,by decide +kernel⟩
theorem fitDual4_08 : Cert 4 2 [19, 37, 74, 140] := ⟨_,_,Dual08.valid4,by decide +kernel⟩
theorem fitDual3_08 : Cert 3 2 [19, 37, 74, 140] := ⟨_,_,Dual08.valid3,by decide +kernel⟩
theorem fitDual4_09 : Cert 4 2 [11, 21, 38, 196] := ⟨_,_,Dual09.valid4,by decide +kernel⟩
theorem fitDual3_09 : Cert 3 2 [11, 21, 38, 196] := ⟨_,_,Dual09.valid3,by decide +kernel⟩
theorem blockDual0 : ∀ t ∈ catalog0, Cert 4 2 t ∧ Cert 3 2 t := by
  intro t h
  unfold catalog0 at h
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_00,fitDual3_00⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_01,fitDual3_01⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_02,fitDual3_02⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_03,fitDual3_03⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_04,fitDual3_04⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_05,fitDual3_05⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_06,fitDual3_06⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_07,fitDual3_07⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_08,fitDual3_08⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_09,fitDual3_09⟩
  simp at h
end EFL13M33Three.Cross.Grid.Frame
