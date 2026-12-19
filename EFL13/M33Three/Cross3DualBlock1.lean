module
public import EFL13.M33Three.LeafCrossFork
public import EFL13.M33Three.Cross3Dual10
public import EFL13.M33Three.Cross3Dual11
public import EFL13.M33Three.Cross3Dual12
public import EFL13.M33Three.Cross3Dual13
public import EFL13.M33Three.Cross3Dual14
public import EFL13.M33Three.Cross3Dual15
public import EFL13.M33Three.Cross3Dual16
public import EFL13.M33Three.Cross3Dual17
public import EFL13.M33Three.Cross3Dual18
public import EFL13.M33Three.Cross3Dual19
@[expose] public section

namespace EFL13M33Three.Cross.Grid.Frame
set_option maxHeartbeats 0
theorem fitDual4_10 : Cert 4 2 [13, 49, 194, 770] := ⟨_,_,Dual10.valid4,by decide +kernel⟩
theorem fitDual3_10 : Cert 3 2 [13, 49, 194, 770] := ⟨_,_,Dual10.valid3,by decide +kernel⟩
theorem fitDual4_11 : Cert 4 2 [7, 25, 98, 386] := ⟨_,_,Dual11.valid4,by decide +kernel⟩
theorem fitDual3_11 : Cert 3 2 [7, 25, 98, 386] := ⟨_,_,Dual11.valid3,by decide +kernel⟩
theorem fitDual4_12 : Cert 4 2 [7, 25, 97, 896] := ⟨_,_,Dual12.valid4,by decide +kernel⟩
theorem fitDual3_12 : Cert 3 2 [7, 25, 97, 896] := ⟨_,_,Dual12.valid3,by decide +kernel⟩
theorem fitDual4_13 : Cert 4 2 [7, 25, 97, 385] := ⟨_,_,Dual13.valid4,by decide +kernel⟩
theorem fitDual3_13 : Cert 3 2 [7, 25, 97, 385] := ⟨_,_,Dual13.valid3,by decide +kernel⟩
theorem fitDual4_14 : Cert 4 2 [1027, 13, 112, 896] := ⟨_,_,Dual14.valid4,by decide +kernel⟩
theorem fitDual3_14 : Cert 3 2 [1027, 13, 112, 896] := ⟨_,_,Dual14.valid3,by decide +kernel⟩
theorem fitDual4_15 : Cert 4 2 [1027, 13, 50, 448] := ⟨_,_,Dual15.valid4,by decide +kernel⟩
theorem fitDual3_15 : Cert 3 2 [1027, 13, 50, 448] := ⟨_,_,Dual15.valid3,by decide +kernel⟩
theorem fitDual4_16 : Cert 4 2 [1027, 13, 22, 224] := ⟨_,_,Dual16.valid4,by decide +kernel⟩
theorem fitDual3_16 : Cert 3 2 [1027, 13, 22, 224] := ⟨_,_,Dual16.valid3,by decide +kernel⟩
theorem fitDual4_17 : Cert 4 2 [1027, 13, 22, 104] := ⟨_,_,Dual17.valid4,by decide +kernel⟩
theorem fitDual3_17 : Cert 3 2 [1027, 13, 22, 104] := ⟨_,_,Dual17.valid3,by decide +kernel⟩
theorem fitDual4_18 : Cert 4 2 [1027, 13, 22, 56] := ⟨_,_,Dual18.valid4,by decide +kernel⟩
theorem fitDual3_18 : Cert 3 2 [1027, 13, 22, 56] := ⟨_,_,Dual18.valid3,by decide +kernel⟩
theorem fitDual4_19 : Cert 4 2 [1027, 13, 50, 196] := ⟨_,_,Dual19.valid4,by decide +kernel⟩
theorem fitDual3_19 : Cert 3 2 [1027, 13, 50, 196] := ⟨_,_,Dual19.valid3,by decide +kernel⟩
theorem blockDual1 : ∀ t ∈ catalog1, Cert 4 2 t ∧ Cert 3 2 t := by
  intro t h
  unfold catalog1 at h
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_10,fitDual3_10⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_11,fitDual3_11⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_12,fitDual3_12⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_13,fitDual3_13⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_14,fitDual3_14⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_15,fitDual3_15⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_16,fitDual3_16⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_17,fitDual3_17⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_18,fitDual3_18⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_19,fitDual3_19⟩
  simp at h
end EFL13M33Three.Cross.Grid.Frame
