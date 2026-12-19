module
public import EFL13.Wanted
@[expose] public section

namespace EFL4Long

def models_4_5_5_5 : List Model := [
  ⟨{3,6,8,11}, {1,6,7,9,12}, {4,5,9,10,11}, {0,1,2,3,4}, four 1 0 2 4⟩,
]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
private theorem table_keys : models_4_5_5_5.map Model.key = wanted ⟨4,5,5,5⟩ := by decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 8192 in
private theorem table_good : ∀ m ∈ models_4_5_5_5, m.Good ⟨4,5,5,5⟩ := by decide +kernel

theorem profile_4_5_5_5 : ∀ k ∈ wanted ⟨4,5,5,5⟩, Realized ⟨4,5,5,5⟩ k :=
  fun _ hk => realized_of_table models_4_5_5_5 table_keys table_good hk

end EFL4Long
