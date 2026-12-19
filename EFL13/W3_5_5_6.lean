module
public import EFL13.Wanted
@[expose] public section

namespace EFL4Long

def models_3_5_5_6 : List Model := [
  ⟨{2,7,9}, {4,7,8,11,12}, {5,6,9,10,11}, {0,1,2,3,4,5}, four 11 3 2 5⟩,
]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
private theorem table_keys : models_3_5_5_6.map Model.key = wanted ⟨3,5,5,6⟩ := by decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 8192 in
private theorem table_good : ∀ m ∈ models_3_5_5_6, m.Good ⟨3,5,5,6⟩ := by decide +kernel

theorem profile_3_5_5_6 : ∀ k ∈ wanted ⟨3,5,5,6⟩, Realized ⟨3,5,5,6⟩ k :=
  fun _ hk => realized_of_table models_3_5_5_6 table_keys table_good hk

end EFL4Long
