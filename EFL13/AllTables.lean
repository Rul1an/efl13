module
public import EFL13.WidthsBound
public import EFL13.W3_3_3_3
public import EFL13.W3_3_3_4
public import EFL13.W3_3_3_5
public import EFL13.W3_3_3_6
public import EFL13.W3_3_3_7
public import EFL13.W3_3_3_8
public import EFL13.W3_3_3_9
public import EFL13.W3_3_3_10
public import EFL13.W3_3_4_4
public import EFL13.W3_3_4_5
public import EFL13.W3_3_4_6
public import EFL13.W3_3_4_7
public import EFL13.W3_3_4_8
public import EFL13.W3_3_4_9
public import EFL13.W3_3_5_5
public import EFL13.W3_3_5_6
public import EFL13.W3_3_5_7
public import EFL13.W3_3_5_8
public import EFL13.W3_3_6_6
public import EFL13.W3_3_6_7
public import EFL13.W3_4_4_4
public import EFL13.W3_4_4_5
public import EFL13.W3_4_4_6
public import EFL13.W3_4_4_7
public import EFL13.W3_4_4_8
public import EFL13.W3_4_5_5
public import EFL13.W3_4_5_6
public import EFL13.W3_4_5_7
public import EFL13.W3_4_6_6
public import EFL13.W3_5_5_5
public import EFL13.W3_5_5_6
public import EFL13.W4_4_4_4
public import EFL13.W4_4_4_5
public import EFL13.W4_4_4_6
public import EFL13.W4_4_4_7
public import EFL13.W4_4_5_5
public import EFL13.W4_4_5_6
public import EFL13.W4_5_5_5
@[expose] public section

namespace EFL4Long

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem coverage : possibleWidths = [
  ⟨3,3,3,3⟩, ⟨3,3,3,4⟩, ⟨3,3,3,5⟩, ⟨3,3,3,6⟩, ⟨3,3,3,7⟩, ⟨3,3,3,8⟩, ⟨3,3,3,9⟩, ⟨3,3,3,10⟩,
  ⟨3,3,4,4⟩, ⟨3,3,4,5⟩, ⟨3,3,4,6⟩, ⟨3,3,4,7⟩, ⟨3,3,4,8⟩, ⟨3,3,4,9⟩, ⟨3,3,5,5⟩, ⟨3,3,5,6⟩,
  ⟨3,3,5,7⟩, ⟨3,3,5,8⟩, ⟨3,3,6,6⟩, ⟨3,3,6,7⟩, ⟨3,4,4,4⟩, ⟨3,4,4,5⟩, ⟨3,4,4,6⟩, ⟨3,4,4,7⟩,
  ⟨3,4,4,8⟩, ⟨3,4,5,5⟩, ⟨3,4,5,6⟩, ⟨3,4,5,7⟩, ⟨3,4,6,6⟩, ⟨3,5,5,5⟩, ⟨3,5,5,6⟩, ⟨4,4,4,4⟩,
  ⟨4,4,4,5⟩, ⟨4,4,4,6⟩, ⟨4,4,4,7⟩, ⟨4,4,5,5⟩, ⟨4,4,5,6⟩, ⟨4,5,5,5⟩,
] := by decide +kernel

theorem realized_all : ∀ w ∈ possibleWidths, ∀ k ∈ wanted w, Realized w k := by
  rw [coverage]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨
    profile_3_3_3_3, profile_3_3_3_4, profile_3_3_3_5, profile_3_3_3_6,
    profile_3_3_3_7, profile_3_3_3_8, profile_3_3_3_9, profile_3_3_3_10,
    profile_3_3_4_4, profile_3_3_4_5, profile_3_3_4_6, profile_3_3_4_7,
    profile_3_3_4_8, profile_3_3_4_9, profile_3_3_5_5, profile_3_3_5_6,
    profile_3_3_5_7, profile_3_3_5_8, profile_3_3_6_6, profile_3_3_6_7,
    profile_3_4_4_4, profile_3_4_4_5, profile_3_4_4_6, profile_3_4_4_7,
    profile_3_4_4_8, profile_3_4_5_5, profile_3_4_5_6, profile_3_4_5_7,
    profile_3_4_6_6, profile_3_5_5_5, profile_3_5_5_6, profile_4_4_4_4,
    profile_4_4_4_5, profile_4_4_4_6, profile_4_4_4_7, profile_4_4_5_5,
    profile_4_4_5_6, profile_4_5_5_5, fun _ => trivial⟩

end EFL4Long
