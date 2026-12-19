module
public import EFL13.M33Three.LeafCrossFork
public import EFL13.M33Three.Cross3Dual50
public import EFL13.M33Three.Cross3Dual51
public import EFL13.M33Three.Cross3Dual52
public import EFL13.M33Three.Cross3Dual53
public import EFL13.M33Three.Cross3Dual54
public import EFL13.M33Three.Cross3Dual55
public import EFL13.M33Three.Cross3Dual56
public import EFL13.M33Three.Cross3Dual57
public import EFL13.M33Three.Cross3Dual58
public import EFL13.M33Three.Cross3Dual59
@[expose] public section

namespace EFL13M33Three.Cross.Grid.Frame
set_option maxHeartbeats 0
theorem fitDual4_50 : Cert 4 2 [1029, 1034, 49, 194] := ⟨_,_,Dual50.valid4,by decide +kernel⟩
theorem fitDual3_50 : Cert 3 2 [1029, 1034, 49, 194] := ⟨_,_,Dual50.valid3,by decide +kernel⟩
theorem fitDual4_51 : Cert 4 2 [1033, 1042, 37, 70] := ⟨_,_,Dual51.valid4,by decide +kernel⟩
theorem fitDual3_51 : Cert 3 2 [1033, 1042, 37, 70] := ⟨_,_,Dual51.valid3,by decide +kernel⟩
theorem fitDual4_52 : Cert 4 2 [1029, 1048, 35, 194] := ⟨_,_,Dual52.valid4,by decide +kernel⟩
theorem fitDual3_52 : Cert 3 2 [1029, 1048, 35, 194] := ⟨_,_,Dual52.valid3,by decide +kernel⟩
theorem fitDual4_53 : Cert 4 2 [1029, 1034, 19, 98] := ⟨_,_,Dual53.valid4,by decide +kernel⟩
theorem fitDual3_53 : Cert 3 2 [1029, 1034, 19, 98] := ⟨_,_,Dual53.valid3,by decide +kernel⟩
theorem fitDual4_54 : Cert 4 2 [1030, 1048, 97, 385] := ⟨_,_,Dual54.valid4,by decide +kernel⟩
theorem fitDual3_54 : Cert 3 2 [1030, 1048, 97, 385] := ⟨_,_,Dual54.valid3,by decide +kernel⟩
theorem fitDual4_55 : Cert 4 2 [1027, 1036, 49, 193] := ⟨_,_,Dual55.valid4,by decide +kernel⟩
theorem fitDual3_55 : Cert 3 2 [1027, 1036, 49, 193] := ⟨_,_,Dual55.valid3,by decide +kernel⟩
theorem fitDual4_56 : Cert 4 2 [1027, 1036, 1072, 448] := ⟨_,_,Dual56.valid4,by decide +kernel⟩
theorem fitDual3_56 : Cert 3 2 [1027, 1036, 1072, 448] := ⟨_,_,Dual56.valid3,by decide +kernel⟩
theorem fitDual4_57 : Cert 4 2 [1027, 1036, 1072, 193] := ⟨_,_,Dual57.valid4,by decide +kernel⟩
theorem fitDual3_57 : Cert 3 2 [1027, 1036, 1072, 193] := ⟨_,_,Dual57.valid3,by decide +kernel⟩
theorem fitDual4_58 : Cert 4 2 [1029, 1034, 1072, 67] := ⟨_,_,Dual58.valid4,by decide +kernel⟩
theorem fitDual3_58 : Cert 3 2 [1029, 1034, 1072, 67] := ⟨_,_,Dual58.valid3,by decide +kernel⟩
theorem fitDual4_59 : Cert 4 2 [1033, 1042, 1060, 7] := ⟨_,_,Dual59.valid4,by decide +kernel⟩
theorem fitDual3_59 : Cert 3 2 [1033, 1042, 1060, 7] := ⟨_,_,Dual59.valid3,by decide +kernel⟩
theorem blockDual5 : ∀ t ∈ catalog5, Cert 4 2 t ∧ Cert 3 2 t := by
  intro t h
  unfold catalog5 at h
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_50,fitDual3_50⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_51,fitDual3_51⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_52,fitDual3_52⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_53,fitDual3_53⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_54,fitDual3_54⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_55,fitDual3_55⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_56,fitDual3_56⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_57,fitDual3_57⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_58,fitDual3_58⟩
  rcases List.mem_cons.mp h with e|h
  · subst t; exact ⟨fitDual4_59,fitDual3_59⟩
  simp at h
end EFL13M33Three.Cross.Grid.Frame
