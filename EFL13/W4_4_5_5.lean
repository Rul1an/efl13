module
public import EFL13.Wanted
@[expose] public section

namespace EFL4Long

def models_4_4_5_5 : List Model := [
  ⟨{4,7,8,10}, {0,6,7,11}, {0,1,2,3,4}, {5,6,8,9,12}, four 1 11 4 4⟩,
  ⟨{4,5,10,11}, {8,9,11,12}, {3,5,6,7,9}, {0,1,2,3,4}, four 2 7 12 4⟩,
  ⟨{8,9,11,12}, {4,5,10,11}, {3,5,6,7,9}, {0,1,2,3,4}, four 7 2 12 4⟩,
  ⟨{4,5,10,11}, {8,9,11,12}, {0,1,2,3,4}, {3,5,6,7,9}, four 2 7 4 12⟩,
  ⟨{8,9,11,12}, {4,5,10,11}, {0,1,2,3,4}, {3,5,6,7,9}, four 7 2 4 12⟩,
  ⟨{3,6,9,12}, {1,4,7,10}, {5,6,8,10,11}, {0,1,2,3,5}, four 2 11 3 5⟩,
  ⟨{0,1,3,6}, {0,2,4,7}, {1,2,5,8,9}, {3,4,5,10,11}, four 6 7 10 1⟩,
  ⟨{4,5,10,11}, {4,7,9,12}, {0,1,2,3,4}, {3,5,6,7,8}, four 2 3 4 11⟩,
  ⟨{4,5,10,11}, {4,7,9,12}, {3,5,6,7,8}, {0,1,2,3,4}, four 2 3 11 4⟩,
  ⟨{3,5,10,12}, {4,6,9,10}, {3,6,7,8,11}, {0,1,2,3,4}, four 2 0 1 4⟩,
  ⟨{4,6,9,10}, {3,5,10,12}, {3,6,7,8,11}, {0,1,2,3,4}, four 0 2 1 4⟩,
]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
private theorem table_keys : models_4_4_5_5.map Model.key = wanted ⟨4,4,5,5⟩ := by decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 8192 in
private theorem table_good : ∀ m ∈ models_4_4_5_5, m.Good ⟨4,4,5,5⟩ := by decide +kernel

theorem profile_4_4_5_5 : ∀ k ∈ wanted ⟨4,4,5,5⟩, Realized ⟨4,4,5,5⟩ k :=
  fun _ hk => realized_of_table models_4_4_5_5 table_keys table_good hk

end EFL4Long
