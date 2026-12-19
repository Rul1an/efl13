module
public import EFL13.Wanted
@[expose] public section

namespace EFL4Long

def models_3_3_3_10 : List Model := [
  ⟨{5,7,9}, {4,7,8}, {3,4,5}, {0,1,2,3,6,8,9,10,11,12}, four 1 11 8 12⟩,
]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
private theorem table_keys : models_3_3_3_10.map Model.key = wanted ⟨3,3,3,10⟩ := by decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 8192 in
private theorem table_good : ∀ m ∈ models_3_3_3_10, m.Good ⟨3,3,3,10⟩ := by decide +kernel

theorem profile_3_3_3_10 : ∀ k ∈ wanted ⟨3,3,3,10⟩, Realized ⟨3,3,3,10⟩ k :=
  fun _ hk => realized_of_table models_3_3_3_10 table_keys table_good hk

end EFL4Long
