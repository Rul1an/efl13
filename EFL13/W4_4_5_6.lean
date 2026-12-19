module
public import EFL13.Wanted
@[expose] public section

namespace EFL4Long

def models_4_4_5_6 : List Model := [
  ⟨{0,1,3,6}, {0,2,4,7}, {1,2,5,8,9}, {3,4,5,10,11,12}, four 6 7 10 2⟩,
]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
private theorem table_keys : models_4_4_5_6.map Model.key = wanted ⟨4,4,5,6⟩ := by decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 8192 in
private theorem table_good : ∀ m ∈ models_4_4_5_6, m.Good ⟨4,4,5,6⟩ := by decide +kernel

theorem profile_4_4_5_6 : ∀ k ∈ wanted ⟨4,4,5,6⟩, Realized ⟨4,4,5,6⟩ k :=
  fun _ hk => realized_of_table models_4_4_5_6 table_keys table_good hk

end EFL4Long
