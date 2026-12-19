module
public import EFL13.Wanted
@[expose] public section

namespace EFL4Long

def models_3_4_5_7 : List Model := [
  ⟨{2,11,12}, {0,3,9,12}, {3,6,7,10,11}, {0,1,2,4,5,7,8}, four 1 12 0 9⟩,
]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
private theorem table_keys : models_3_4_5_7.map Model.key = wanted ⟨3,4,5,7⟩ := by decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 8192 in
private theorem table_good : ∀ m ∈ models_3_4_5_7, m.Good ⟨3,4,5,7⟩ := by decide +kernel

theorem profile_3_4_5_7 : ∀ k ∈ wanted ⟨3,4,5,7⟩, Realized ⟨3,4,5,7⟩ k :=
  fun _ hk => realized_of_table models_3_4_5_7 table_keys table_good hk

end EFL4Long
