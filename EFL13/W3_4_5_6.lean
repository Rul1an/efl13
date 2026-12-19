module
public import EFL13.Wanted
@[expose] public section

namespace EFL4Long

def models_3_4_5_6 : List Model := [
  ⟨{4,6,7}, {0,5,6,10}, {0,1,2,3,4}, {7,8,9,10,11,12}, four 11 10 5 6⟩,
  ⟨{5,8,12}, {9,10,11,12}, {4,6,7,8,9}, {0,1,2,3,4,5}, four 4 8 0 5⟩,
  ⟨{6,9,11}, {5,6,8,10}, {4,7,8,9,12}, {0,1,2,3,4,5}, four 4 2 3 5⟩,
  ⟨{2,6,8}, {4,6,10,12}, {5,7,8,9,11}, {0,1,2,3,4,5}, four 10 3 3 5⟩,
  ⟨{2,7,10}, {4,6,8,10}, {3,5,8,9,11}, {0,1,2,4,11,12}, four 1 3 1 12⟩,
  ⟨{2,8,11}, {4,6,10,12}, {5,6,7,8,9}, {0,1,2,3,4,5}, four 0 3 1 5⟩,
  ⟨{0,1,3}, {0,2,4,6}, {1,2,5,7,8}, {3,4,5,9,10,11}, four 3 6 9 1⟩,
  ⟨{2,7,11}, {4,7,8,12}, {5,6,7,9,10}, {0,1,2,3,4,5}, four 0 3 2 5⟩,
  ⟨{3,5,12}, {2,5,6,7}, {3,4,6,8,11}, {0,1,4,5,9,10}, four 2 9 1 10⟩,
  ⟨{4,11,12}, {5,8,10,11}, {4,6,7,8,9}, {0,1,2,3,4,5}, four 3 2 0 5⟩,
  ⟨{5,10,11}, {4,6,8,10}, {4,7,9,11,12}, {0,1,2,3,4,5}, four 2 1 3 5⟩,
]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
private theorem table_keys : models_3_4_5_6.map Model.key = wanted ⟨3,4,5,6⟩ := by decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 8192 in
private theorem table_good : ∀ m ∈ models_3_4_5_6, m.Good ⟨3,4,5,6⟩ := by decide +kernel

theorem profile_3_4_5_6 : ∀ k ∈ wanted ⟨3,4,5,6⟩, Realized ⟨3,4,5,6⟩ k :=
  fun _ hk => realized_of_table models_3_4_5_6 table_keys table_good hk

end EFL4Long
