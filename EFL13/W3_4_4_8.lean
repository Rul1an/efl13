module
public import EFL13.Wanted
@[expose] public section

namespace EFL4Long

def models_3_4_4_8 : List Model := [
  ⟨{6,9,10}, {2,4,8,9}, {3,5,8,10}, {0,1,4,5,6,7,11,12}, four 2 11 0 12⟩,
]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
private theorem table_keys : models_3_4_4_8.map Model.key = wanted ⟨3,4,4,8⟩ := by decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 8192 in
private theorem table_good : ∀ m ∈ models_3_4_4_8, m.Good ⟨3,4,4,8⟩ := by decide +kernel

theorem profile_3_4_4_8 : ∀ k ∈ wanted ⟨3,4,4,8⟩, Realized ⟨3,4,4,8⟩ k :=
  fun _ hk => realized_of_table models_3_4_4_8 table_keys table_good hk

end EFL4Long
