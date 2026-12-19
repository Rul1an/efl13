module
public import EFL13.M33Three.LeafCrossFork
public import EFL13.M33Three.Cross3Dual30
public import EFL13.M33Three.Cross3Dual31
public import EFL13.M33Three.Cross3Dual32
public import EFL13.M33Three.Cross3Dual33
public import EFL13.M33Three.Cross3Dual34
public import EFL13.M33Three.Cross3Dual35
public import EFL13.M33Three.Cross3Dual36
public import EFL13.M33Three.Cross3Dual37
public import EFL13.M33Three.Cross3Dual38
public import EFL13.M33Three.Cross3Dual39
@[expose] public section

namespace EFL13M33Three.Cross.Grid.Frame
set_option maxHeartbeats 0
theorem fitDual4_30 : Cert 4 2 [1029, 11, 50, 194] := ⟨_,_,Dual30.valid4,by decide +kernel⟩
theorem fitDual3_30 : Cert 3 2 [1029, 11, 50, 194] := ⟨_,_,Dual30.valid3,by decide +kernel⟩
theorem fitDual4_31 : Cert 4 2 [1030, 25, 97, 896] := ⟨_,_,Dual31.valid4,by decide +kernel⟩
theorem fitDual3_31 : Cert 3 2 [1030, 25, 97, 896] := ⟨_,_,Dual31.valid3,by decide +kernel⟩
theorem fitDual4_32 : Cert 4 2 [1036, 19, 97, 386] := ⟨_,_,Dual32.valid4,by decide +kernel⟩
theorem fitDual3_32 : Cert 3 2 [1036, 19, 97, 386] := ⟨_,_,Dual32.valid3,by decide +kernel⟩
theorem fitDual4_33 : Cert 4 2 [1048, 35, 69, 134] := ⟨_,_,Dual33.valid4,by decide +kernel⟩
theorem fitDual3_33 : Cert 3 2 [1048, 35, 69, 134] := ⟨_,_,Dual33.valid3,by decide +kernel⟩
theorem fitDual4_34 : Cert 4 2 [1036, 19, 37, 70] := ⟨_,_,Dual34.valid4,by decide +kernel⟩
theorem fitDual3_34 : Cert 3 2 [1036, 19, 37, 70] := ⟨_,_,Dual34.valid3,by decide +kernel⟩
theorem fitDual4_35 : Cert 4 2 [1030, 11, 49, 194] := ⟨_,_,Dual35.valid4,by decide +kernel⟩
theorem fitDual3_35 : Cert 3 2 [1030, 11, 49, 194] := ⟨_,_,Dual35.valid3,by decide +kernel⟩
theorem fitDual4_36 : Cert 4 2 [1027, 13, 49, 448] := ⟨_,_,Dual36.valid4,by decide +kernel⟩
theorem fitDual3_36 : Cert 3 2 [1027, 13, 49, 448] := ⟨_,_,Dual36.valid3,by decide +kernel⟩
theorem fitDual4_37 : Cert 4 2 [1030, 25, 97, 385] := ⟨_,_,Dual37.valid4,by decide +kernel⟩
theorem fitDual3_37 : Cert 3 2 [1030, 25, 97, 385] := ⟨_,_,Dual37.valid3,by decide +kernel⟩
theorem fitDual4_38 : Cert 4 2 [1027, 13, 49, 193] := ⟨_,_,Dual38.valid4,by decide +kernel⟩
theorem fitDual3_38 : Cert 3 2 [1027, 13, 49, 193] := ⟨_,_,Dual38.valid3,by decide +kernel⟩
theorem fitDual4_39 : Cert 4 2 [1027, 1036, 112, 896] := ⟨_,_,Dual39.valid4,by decide +kernel⟩
theorem fitDual3_39 : Cert 3 2 [1027, 1036, 112, 896] := ⟨_,_,Dual39.valid3,by decide +kernel⟩
theorem blockDual3 : ∀ t ∈ catalog3, Cert 4 2 t ∧ Cert 3 2 t := by
  intro t h
  unfold catalog3 at h
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_30,fitDual3_30⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_31,fitDual3_31⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_32,fitDual3_32⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_33,fitDual3_33⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_34,fitDual3_34⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_35,fitDual3_35⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_36,fitDual3_36⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_37,fitDual3_37⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_38,fitDual3_38⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_39,fitDual3_39⟩
  simp at h
end EFL13M33Three.Cross.Grid.Frame
