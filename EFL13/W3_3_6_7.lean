module
public import EFL13.Wanted
@[expose] public section

namespace EFL4Long

def models_3_3_6_7 : List Model := [
  ⟨{2,8,10}, {0,10,12}, {6,7,8,9,11,12}, {0,1,2,3,4,5,6}, four 10 12 5 6⟩,
]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
private theorem table_keys : models_3_3_6_7.map Model.key = wanted ⟨3,3,6,7⟩ := by decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 8192 in
private theorem table_good : ∀ m ∈ models_3_3_6_7, m.Good ⟨3,3,6,7⟩ := by decide +kernel

theorem profile_3_3_6_7 : ∀ k ∈ wanted ⟨3,3,6,7⟩, Realized ⟨3,3,6,7⟩ k :=
  fun _ hk => realized_of_table models_3_3_6_7 table_keys table_good hk

end EFL4Long
