module
public import EFL13.Wanted
@[expose] public section

namespace EFL4Long

def models_3_4_6_6 : List Model := [
  ⟨{2,8,11}, {4,6,9,11}, {5,7,8,9,10,12}, {0,1,2,3,4,5}, four 0 2 4 5⟩,
]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
private theorem table_keys : models_3_4_6_6.map Model.key = wanted ⟨3,4,6,6⟩ := by decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 8192 in
private theorem table_good : ∀ m ∈ models_3_4_6_6, m.Good ⟨3,4,6,6⟩ := by decide +kernel

theorem profile_3_4_6_6 : ∀ k ∈ wanted ⟨3,4,6,6⟩, Realized ⟨3,4,6,6⟩ k :=
  fun _ hk => realized_of_table models_3_4_6_6 table_keys table_good hk

end EFL4Long
