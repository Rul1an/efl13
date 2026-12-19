module
public import EFL13.Wanted
@[expose] public section

namespace EFL4Long

def models_3_3_3_9 : List Model := [
  ⟨{3,6,7}, {4,7,8}, {4,5,6}, {0,1,2,3,8,9,10,11,12}, four 10 11 9 12⟩,
  ⟨{3,6,7}, {4,5,6}, {4,7,8}, {0,1,2,3,8,9,10,11,12}, four 10 9 11 12⟩,
  ⟨{4,5,6}, {3,6,7}, {4,7,8}, {0,1,2,3,8,9,10,11,12}, four 9 10 11 12⟩,
  ⟨{3,4,5}, {3,6,8}, {4,7,9}, {0,1,2,5,6,7,10,11,12}, four 8 11 0 12⟩,
  ⟨{3,6,8}, {3,4,5}, {4,7,9}, {0,1,2,5,6,7,10,11,12}, four 11 8 0 12⟩,
  ⟨{3,6,8}, {4,7,9}, {3,4,5}, {0,1,2,5,6,7,10,11,12}, four 11 0 8 12⟩,
  ⟨{5,6,8}, {4,6,7}, {3,4,5}, {0,1,2,3,7,8,9,10,11}, four 0 10 8 11⟩,
  ⟨{5,8,9}, {5,6,7}, {3,4,5}, {0,1,2,4,6,8,10,11,12}, four 1 0 8 12⟩,
  ⟨{3,6,8}, {4,6,9}, {3,4,5}, {0,1,2,5,6,7,10,11,12}, four 11 0 8 12⟩,
  ⟨{3,6,8}, {3,4,5}, {4,6,9}, {0,1,2,5,6,7,10,11,12}, four 11 8 0 12⟩,
  ⟨{3,4,5}, {3,6,8}, {4,6,9}, {0,1,2,5,6,7,10,11,12}, four 8 11 0 12⟩,
]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
private theorem table_keys : models_3_3_3_9.map Model.key = wanted ⟨3,3,3,9⟩ := by decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 8192 in
private theorem table_good : ∀ m ∈ models_3_3_3_9, m.Good ⟨3,3,3,9⟩ := by decide +kernel

theorem profile_3_3_3_9 : ∀ k ∈ wanted ⟨3,3,3,9⟩, Realized ⟨3,3,3,9⟩ k :=
  fun _ hk => realized_of_table models_3_3_3_9 table_keys table_good hk

end EFL4Long
