module
public import EFL13.Wanted
@[expose] public section

namespace EFL4Long

def models_3_4_4_7 : List Model := [
  ⟨{2,3,5}, {2,4,6,8}, {3,4,9,10}, {0,1,5,6,7,11,12}, four 7 10 0 12⟩,
  ⟨{2,3,5}, {3,4,9,10}, {2,4,6,8}, {0,1,5,6,7,11,12}, four 7 0 10 12⟩,
  ⟨{3,7,8}, {4,6,7,9}, {2,3,4,5}, {0,1,2,6,10,11,12}, four 11 0 7 12⟩,
  ⟨{3,6,7}, {7,8,9,10}, {2,3,4,5}, {0,1,4,6,8,11,12}, four 10 4 7 12⟩,
  ⟨{6,7,9}, {4,6,8,10}, {2,3,4,5}, {0,1,5,7,8,11,12}, four 2 1 7 12⟩,
  ⟨{6,7,9}, {2,3,4,5}, {4,6,8,10}, {0,1,5,7,8,11,12}, four 2 7 1 12⟩,
  ⟨{2,3,5}, {2,4,6,8}, {3,4,7,9}, {0,1,5,6,7,10,11}, four 7 10 12 11⟩,
  ⟨{4,7,9}, {4,6,8,10}, {2,3,4,5}, {0,1,5,6,7,11,12}, four 0 1 7 12⟩,
  ⟨{5,8,10}, {2,3,4,5}, {4,7,8,9}, {0,1,5,6,7,11,12}, four 2 7 0 12⟩,
  ⟨{5,8,10}, {4,7,8,9}, {2,3,4,5}, {0,1,5,6,7,11,12}, four 2 0 7 12⟩,
  ⟨{5,8,9}, {4,7,9,10}, {2,3,4,5}, {0,1,4,6,8,11,12}, four 0 1 7 12⟩,
]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
private theorem table_keys : models_3_4_4_7.map Model.key = wanted ⟨3,4,4,7⟩ := by decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 8192 in
private theorem table_good : ∀ m ∈ models_3_4_4_7, m.Good ⟨3,4,4,7⟩ := by decide +kernel

theorem profile_3_4_4_7 : ∀ k ∈ wanted ⟨3,4,4,7⟩, Realized ⟨3,4,4,7⟩ k :=
  fun _ hk => realized_of_table models_3_4_4_7 table_keys table_good hk

end EFL4Long
