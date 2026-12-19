module
public import EFL13.Wanted
@[expose] public section

namespace EFL4Long

def models_4_4_4_7 : List Model := [
  ⟨{2,3,5,8}, {2,4,6,9}, {3,4,7,10}, {0,1,5,6,7,11,12}, four 10 11 0 12⟩,
]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
private theorem table_keys : models_4_4_4_7.map Model.key = wanted ⟨4,4,4,7⟩ := by decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 8192 in
private theorem table_good : ∀ m ∈ models_4_4_4_7, m.Good ⟨4,4,4,7⟩ := by decide +kernel

theorem profile_4_4_4_7 : ∀ k ∈ wanted ⟨4,4,4,7⟩, Realized ⟨4,4,4,7⟩ k :=
  fun _ hk => realized_of_table models_4_4_4_7 table_keys table_good hk

end EFL4Long
