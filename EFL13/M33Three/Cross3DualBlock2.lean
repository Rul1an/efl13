module
public import EFL13.M33Three.LeafCrossFork
public import EFL13.M33Three.Cross3Dual20
public import EFL13.M33Three.Cross3Dual21
public import EFL13.M33Three.Cross3Dual22
public import EFL13.M33Three.Cross3Dual23
public import EFL13.M33Three.Cross3Dual24
public import EFL13.M33Three.Cross3Dual25
public import EFL13.M33Three.Cross3Dual26
public import EFL13.M33Three.Cross3Dual27
public import EFL13.M33Three.Cross3Dual28
public import EFL13.M33Three.Cross3Dual29
@[expose] public section

namespace EFL13M33Three.Cross.Grid.Frame
set_option maxHeartbeats 0
theorem fitDual4_20 : Cert 4 2 [1027, 21, 42, 76] := ⟨_,_,Dual20.valid4,by decide +kernel⟩
theorem fitDual3_20 : Cert 3 2 [1027, 21, 42, 76] := ⟨_,_,Dual20.valid3,by decide +kernel⟩
theorem fitDual4_21 : Cert 4 2 [1027, 13, 22, 100] := ⟨_,_,Dual21.valid4,by decide +kernel⟩
theorem fitDual3_21 : Cert 3 2 [1027, 13, 22, 100] := ⟨_,_,Dual21.valid3,by decide +kernel⟩
theorem fitDual4_22 : Cert 4 2 [1029, 11, 50, 448] := ⟨_,_,Dual22.valid4,by decide +kernel⟩
theorem fitDual3_22 : Cert 3 2 [1029, 11, 50, 448] := ⟨_,_,Dual22.valid3,by decide +kernel⟩
theorem fitDual4_23 : Cert 4 2 [1033, 7, 50, 196] := ⟨_,_,Dual23.valid4,by decide +kernel⟩
theorem fitDual3_23 : Cert 3 2 [1033, 7, 50, 196] := ⟨_,_,Dual23.valid3,by decide +kernel⟩
theorem fitDual4_24 : Cert 4 2 [1041, 7, 42, 76] := ⟨_,_,Dual24.valid4,by decide +kernel⟩
theorem fitDual3_24 : Cert 3 2 [1041, 7, 42, 76] := ⟨_,_,Dual24.valid3,by decide +kernel⟩
theorem fitDual4_25 : Cert 4 2 [1033, 7, 26, 44] := ⟨_,_,Dual25.valid4,by decide +kernel⟩
theorem fitDual3_25 : Cert 3 2 [1033, 7, 26, 44] := ⟨_,_,Dual25.valid3,by decide +kernel⟩
theorem fitDual4_26 : Cert 4 2 [1033, 19, 38, 196] := ⟨_,_,Dual26.valid4,by decide +kernel⟩
theorem fitDual3_26 : Cert 3 2 [1033, 19, 38, 196] := ⟨_,_,Dual26.valid3,by decide +kernel⟩
theorem fitDual4_27 : Cert 4 2 [1029, 11, 22, 100] := ⟨_,_,Dual27.valid4,by decide +kernel⟩
theorem fitDual3_27 : Cert 3 2 [1029, 11, 22, 100] := ⟨_,_,Dual27.valid3,by decide +kernel⟩
theorem fitDual4_28 : Cert 4 2 [1029, 25, 98, 386] := ⟨_,_,Dual28.valid4,by decide +kernel⟩
theorem fitDual3_28 : Cert 3 2 [1029, 25, 98, 386] := ⟨_,_,Dual28.valid3,by decide +kernel⟩
theorem fitDual4_29 : Cert 4 2 [1027, 13, 50, 194] := ⟨_,_,Dual29.valid4,by decide +kernel⟩
theorem fitDual3_29 : Cert 3 2 [1027, 13, 50, 194] := ⟨_,_,Dual29.valid3,by decide +kernel⟩
theorem blockDual2 : ∀ t ∈ catalog2, Cert 4 2 t ∧ Cert 3 2 t := by
  intro t h
  unfold catalog2 at h
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_20,fitDual3_20⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_21,fitDual3_21⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_22,fitDual3_22⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_23,fitDual3_23⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_24,fitDual3_24⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_25,fitDual3_25⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_26,fitDual3_26⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_27,fitDual3_27⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_28,fitDual3_28⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_29,fitDual3_29⟩
  simp at h
end EFL13M33Three.Cross.Grid.Frame
