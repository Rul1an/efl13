module
public import EFL13.Wanted
@[expose] public section

namespace EFL4Long

def models_3_3_5_7 : List Model := [
  ⟨{6,7,8}, {1,7,12}, {8,9,10,11,12}, {0,1,2,3,4,5,6}, four 1 0 6 6⟩,
  ⟨{6,9,12}, {10,11,12}, {5,7,8,9,10}, {0,1,2,3,4,5,6}, four 5 9 2 6⟩,
  ⟨{10,11,12}, {6,9,12}, {5,7,8,9,10}, {0,1,2,3,4,5,6}, four 9 5 2 6⟩,
  ⟨{2,8,10}, {0,10,12}, {5,7,8,9,11}, {0,1,2,3,4,5,6}, four 10 12 3 6⟩,
  ⟨{0,10,12}, {2,8,10}, {5,7,8,9,11}, {0,1,2,3,4,5,6}, four 12 10 3 6⟩,
  ⟨{2,6,9}, {0,1,4}, {3,4,9,11,12}, {0,2,3,5,7,8,10}, four 12 5 2 10⟩,
  ⟨{2,7,9}, {0,4,9}, {4,5,6,7,8}, {0,1,2,3,8,10,11}, four 0 9 12 11⟩,
  ⟨{2,7,11}, {0,7,9}, {6,7,8,10,12}, {0,1,2,3,4,5,6}, four 0 9 5 6⟩,
  ⟨{6,9,11}, {6,10,12}, {5,7,8,9,10}, {0,1,2,3,4,5,6}, four 4 5 2 6⟩,
  ⟨{5,8,11}, {6,8,9}, {5,7,9,10,12}, {0,1,2,3,4,5,6}, four 3 1 4 6⟩,
  ⟨{6,8,9}, {5,8,11}, {5,7,9,10,12}, {0,1,2,3,4,5,6}, four 1 3 4 6⟩,
]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
private theorem table_keys : models_3_3_5_7.map Model.key = wanted ⟨3,3,5,7⟩ := by decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 8192 in
private theorem table_good : ∀ m ∈ models_3_3_5_7, m.Good ⟨3,3,5,7⟩ := by decide +kernel

theorem profile_3_3_5_7 : ∀ k ∈ wanted ⟨3,3,5,7⟩, Realized ⟨3,3,5,7⟩ k :=
  fun _ hk => realized_of_table models_3_3_5_7 table_keys table_good hk

end EFL4Long
