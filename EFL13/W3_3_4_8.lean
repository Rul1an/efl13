module
public import EFL13.Wanted
@[expose] public section

namespace EFL4Long

def models_3_3_4_8 : List Model := [
  ⟨{5,7,10}, {3,9,10}, {2,3,5,6}, {0,1,4,7,8,9,11,12}, four 2 0 8 12⟩,
  ⟨{4,7,8}, {5,7,10}, {2,3,4,5}, {0,1,3,6,8,9,11,12}, four 11 2 7 12⟩,
  ⟨{5,7,10}, {4,7,8}, {2,3,4,5}, {0,1,3,6,8,9,11,12}, four 2 11 7 12⟩,
  ⟨{2,3,5}, {2,4,6}, {5,7,8,10}, {0,1,3,4,8,9,11,12}, four 7 8 2 12⟩,
  ⟨{2,4,6}, {2,3,5}, {5,7,8,10}, {0,1,3,4,8,9,11,12}, four 8 7 2 12⟩,
  ⟨{3,8,9}, {4,7,10}, {2,3,4,5}, {0,1,2,6,9,10,11,12}, four 11 1 7 12⟩,
  ⟨{3,8,9}, {5,6,9}, {2,3,4,5}, {0,1,4,6,7,8,10,11}, four 12 1 7 11⟩,
  ⟨{4,8,10}, {4,6,9}, {2,3,4,5}, {0,1,5,6,7,8,11,12}, four 1 0 7 12⟩,
  ⟨{3,8,9}, {5,7,9}, {2,3,4,5}, {0,1,2,6,9,10,11,12}, four 11 1 7 12⟩,
  ⟨{4,7,10}, {3,9,10}, {2,3,4,5}, {0,1,4,6,8,9,11,12}, four 1 0 7 12⟩,
  ⟨{3,9,10}, {4,7,10}, {2,3,4,5}, {0,1,4,6,8,9,11,12}, four 0 1 7 12⟩,
]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
private theorem table_keys : models_3_3_4_8.map Model.key = wanted ⟨3,3,4,8⟩ := by decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 8192 in
private theorem table_good : ∀ m ∈ models_3_3_4_8, m.Good ⟨3,3,4,8⟩ := by decide +kernel

theorem profile_3_3_4_8 : ∀ k ∈ wanted ⟨3,3,4,8⟩, Realized ⟨3,3,4,8⟩ k :=
  fun _ hk => realized_of_table models_3_3_4_8 table_keys table_good hk

end EFL4Long
