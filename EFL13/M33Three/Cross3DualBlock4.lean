module
public import EFL13.M33Three.LeafCrossFork
public import EFL13.M33Three.Cross3Dual40
public import EFL13.M33Three.Cross3Dual41
public import EFL13.M33Three.Cross3Dual42
public import EFL13.M33Three.Cross3Dual43
public import EFL13.M33Three.Cross3Dual44
public import EFL13.M33Three.Cross3Dual45
public import EFL13.M33Three.Cross3Dual46
public import EFL13.M33Three.Cross3Dual47
public import EFL13.M33Three.Cross3Dual48
public import EFL13.M33Three.Cross3Dual49
@[expose] public section

namespace EFL13M33Three.Cross.Grid.Frame
set_option maxHeartbeats 0
theorem fitDual4_40 : Cert 4 2 [1027, 1036, 49, 448] := ⟨_,_,Dual40.valid4,by decide +kernel⟩
theorem fitDual3_40 : Cert 3 2 [1027, 1036, 49, 448] := ⟨_,_,Dual40.valid3,by decide +kernel⟩
theorem fitDual4_41 : Cert 4 2 [1029, 1034, 19, 224] := ⟨_,_,Dual41.valid4,by decide +kernel⟩
theorem fitDual3_41 : Cert 3 2 [1029, 1034, 19, 224] := ⟨_,_,Dual41.valid3,by decide +kernel⟩
theorem fitDual4_42 : Cert 4 2 [1029, 1034, 19, 100] := ⟨_,_,Dual42.valid4,by decide +kernel⟩
theorem fitDual3_42 : Cert 3 2 [1029, 1034, 19, 100] := ⟨_,_,Dual42.valid3,by decide +kernel⟩
theorem fitDual4_43 : Cert 4 2 [1029, 1034, 19, 44] := ⟨_,_,Dual43.valid4,by decide +kernel⟩
theorem fitDual3_43 : Cert 3 2 [1029, 1034, 19, 44] := ⟨_,_,Dual43.valid3,by decide +kernel⟩
theorem fitDual4_44 : Cert 4 2 [1029, 1034, 19, 28] := ⟨_,_,Dual44.valid4,by decide +kernel⟩
theorem fitDual3_44 : Cert 3 2 [1029, 1034, 19, 28] := ⟨_,_,Dual44.valid3,by decide +kernel⟩
theorem fitDual4_45 : Cert 4 2 [1029, 1042, 11, 44] := ⟨_,_,Dual45.valid4,by decide +kernel⟩
theorem fitDual3_45 : Cert 3 2 [1029, 1042, 11, 44] := ⟨_,_,Dual45.valid3,by decide +kernel⟩
theorem fitDual4_46 : Cert 4 2 [1033, 1042, 7, 100] := ⟨_,_,Dual46.valid4,by decide +kernel⟩
theorem fitDual3_46 : Cert 3 2 [1033, 1042, 7, 100] := ⟨_,_,Dual46.valid3,by decide +kernel⟩
theorem fitDual4_47 : Cert 4 2 [1027, 1036, 49, 194] := ⟨_,_,Dual47.valid4,by decide +kernel⟩
theorem fitDual3_47 : Cert 3 2 [1027, 1036, 49, 194] := ⟨_,_,Dual47.valid3,by decide +kernel⟩
theorem fitDual4_48 : Cert 4 2 [1027, 1048, 37, 70] := ⟨_,_,Dual48.valid4,by decide +kernel⟩
theorem fitDual3_48 : Cert 3 2 [1027, 1048, 37, 70] := ⟨_,_,Dual48.valid3,by decide +kernel⟩
theorem fitDual4_49 : Cert 4 2 [1027, 1036, 21, 38] := ⟨_,_,Dual49.valid4,by decide +kernel⟩
theorem fitDual3_49 : Cert 3 2 [1027, 1036, 21, 38] := ⟨_,_,Dual49.valid3,by decide +kernel⟩
theorem blockDual4 : ∀ t ∈ catalog4, Cert 4 2 t ∧ Cert 3 2 t := by
  intro t h
  unfold catalog4 at h
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_40,fitDual3_40⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_41,fitDual3_41⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_42,fitDual3_42⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_43,fitDual3_43⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_44,fitDual3_44⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_45,fitDual3_45⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_46,fitDual3_46⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_47,fitDual3_47⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_48,fitDual3_48⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_49,fitDual3_49⟩
  simp at h
end EFL13M33Three.Cross.Grid.Frame
