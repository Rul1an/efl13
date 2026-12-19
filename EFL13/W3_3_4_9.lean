module
public import EFL13.Wanted
@[expose] public section

namespace EFL4Long

def models_3_3_4_9 : List Model := [
  ⟨{3,4,6}, {3,5,7}, {4,5,8,9}, {0,1,2,6,7,8,10,11,12}, four 9 10 0 12⟩,
]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
private theorem table_keys : models_3_3_4_9.map Model.key = wanted ⟨3,3,4,9⟩ := by decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 8192 in
private theorem table_good : ∀ m ∈ models_3_3_4_9, m.Good ⟨3,3,4,9⟩ := by decide +kernel

theorem profile_3_3_4_9 : ∀ k ∈ wanted ⟨3,3,4,9⟩, Realized ⟨3,3,4,9⟩ k :=
  fun _ hk => realized_of_table models_3_3_4_9 table_keys table_good hk

end EFL4Long
