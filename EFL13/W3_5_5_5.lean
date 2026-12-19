module
public import EFL13.Wanted
@[expose] public section

namespace EFL4Long

def models_3_5_5_5 : List Model := [
  ⟨{4,7,10}, {0,5,6,7,11}, {0,1,2,3,4}, {5,8,9,10,12}, four 1 11 5 4⟩,
  ⟨{4,7,10}, {0,1,2,3,4}, {0,5,6,7,11}, {5,8,9,10,12}, four 1 5 11 4⟩,
  ⟨{5,10,11}, {4,7,9,11,12}, {3,5,6,7,8}, {0,1,2,3,4}, four 2 3 11 4⟩,
  ⟨{4,7,10}, {0,1,2,3,4}, {5,8,9,10,12}, {0,5,6,7,11}, four 1 5 4 11⟩,
  ⟨{5,10,11}, {4,7,9,11,12}, {0,1,2,3,4}, {3,5,6,7,8}, four 2 3 4 11⟩,
  ⟨{5,10,11}, {0,1,2,3,4}, {4,7,9,11,12}, {3,5,6,7,8}, four 2 4 3 11⟩,
  ⟨{3,6,9}, {1,5,6,7,10}, {4,7,8,9,11}, {0,1,2,3,4}, four 12 11 2 4⟩,
  ⟨{3,9,10}, {3,5,6,8,11}, {0,1,2,3,4}, {4,5,7,9,12}, four 0 1 4 3⟩,
  ⟨{3,9,10}, {3,5,6,8,11}, {4,5,7,9,12}, {0,1,2,3,4}, four 0 1 3 4⟩,
  ⟨{3,9,10}, {4,5,7,9,12}, {3,5,6,8,11}, {0,1,2,3,4}, four 0 3 1 4⟩,
  ⟨{2,4,6}, {0,3,6,7,10}, {2,3,5,9,12}, {1,3,4,8,11}, four 8 10 1 12⟩,
]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
private theorem table_keys : models_3_5_5_5.map Model.key = wanted ⟨3,5,5,5⟩ := by decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 8192 in
private theorem table_good : ∀ m ∈ models_3_5_5_5, m.Good ⟨3,5,5,5⟩ := by decide +kernel

theorem profile_3_5_5_5 : ∀ k ∈ wanted ⟨3,5,5,5⟩, Realized ⟨3,5,5,5⟩ k :=
  fun _ hk => realized_of_table models_3_5_5_5 table_keys table_good hk

end EFL4Long
