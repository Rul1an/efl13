module
public import EFL13.Wanted
@[expose] public section

namespace EFL4Long

def models_3_3_5_8 : List Model := [
  ⟨{1,8,9}, {0,9,10}, {7,8,10,11,12}, {0,1,2,3,4,5,6,7}, four 9 10 6 7⟩,
]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
private theorem table_keys : models_3_3_5_8.map Model.key = wanted ⟨3,3,5,8⟩ := by decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 8192 in
private theorem table_good : ∀ m ∈ models_3_3_5_8, m.Good ⟨3,3,5,8⟩ := by decide +kernel

theorem profile_3_3_5_8 : ∀ k ∈ wanted ⟨3,3,5,8⟩, Realized ⟨3,3,5,8⟩ k :=
  fun _ hk => realized_of_table models_3_3_5_8 table_keys table_good hk

end EFL4Long
