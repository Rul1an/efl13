module
public import EFL13.Wanted
@[expose] public section

namespace EFL4Long

def models_4_4_4_6 : List Model := [
  ⟨{4,8,9,11}, {3,6,9,10}, {1,2,3,4}, {0,5,6,7,8,12}, four 2 0 5 12⟩,
  ⟨{4,8,9,11}, {1,2,3,4}, {3,6,9,10}, {0,5,6,7,8,12}, four 2 5 0 12⟩,
  ⟨{1,2,3,4}, {4,8,9,11}, {3,6,9,10}, {0,5,6,7,8,12}, four 5 2 0 12⟩,
  ⟨{4,6,7,11}, {3,5,7,8}, {1,2,6,9}, {0,2,4,8,10,12}, four 2 10 10 12⟩,
  ⟨{3,5,7,8}, {4,6,7,11}, {1,2,6,9}, {0,2,4,8,10,12}, four 10 2 10 12⟩,
  ⟨{3,5,7,8}, {1,2,6,9}, {4,6,7,11}, {0,2,4,8,10,12}, four 10 10 2 12⟩,
  ⟨{2,5,7,8}, {3,6,7,9}, {1,2,3,4}, {0,1,5,6,10,11}, four 10 12 5 11⟩,
  ⟨{3,5,9,11}, {3,6,7,10}, {1,2,3,4}, {0,4,5,7,8,12}, four 1 0 5 12⟩,
  ⟨{3,6,8,11}, {1,2,3,4}, {4,5,10,11}, {0,3,5,7,9,12}, four 1 5 2 12⟩,
  ⟨{3,6,8,11}, {4,5,10,11}, {1,2,3,4}, {0,3,5,7,9,12}, four 1 2 5 12⟩,
  ⟨{4,5,10,11}, {3,6,8,11}, {1,2,3,4}, {0,3,5,7,9,12}, four 2 1 5 12⟩,
]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
private theorem table_keys : models_4_4_4_6.map Model.key = wanted ⟨4,4,4,6⟩ := by decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 8192 in
private theorem table_good : ∀ m ∈ models_4_4_4_6, m.Good ⟨4,4,4,6⟩ := by decide +kernel

theorem profile_4_4_4_6 : ∀ k ∈ wanted ⟨4,4,4,6⟩, Realized ⟨4,4,4,6⟩ k :=
  fun _ hk => realized_of_table models_4_4_4_6 table_keys table_good hk

end EFL4Long
