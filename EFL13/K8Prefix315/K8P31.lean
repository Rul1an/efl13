module
public import EFL13.Rank5Local.K8Packing
@[expose] public section
namespace K8P31
open EFLK8Packing
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def table : List (Nat × List (Fin 13)) := [(134742016,[0, 4, 1, 2, 6, 3, 5, 2, 1, 5, 1, 0, 7, 8, 0, 4, 2, 0, 7, 3, 8, 1, 7, 0, 10, 6, 4, 9, 6, 2, 3, 5, 10, 9, 5, 8, 3, 11, 8, 10, 9, 6, 5, 4, 3, 8, 9, 6, 3, 7, 4, 2, 5]),(134742024,[0, 6, 1, 3, 2, 5, 4, 2, 3, 1, 1, 8, 0, 7, 0, 3, 6, 0, 8, 7, 2, 1, 0, 10, 5, 9, 8, 2, 4, 3, 9, 4, 5, 4, 6, 10, 9, 11, 10, 6, 7, 4, 5, 4, 8, 6, 9, 10, 7, 5, 3]),(134742528,[0, 2, 3, 1, 6, 5, 4, 2, 3, 1, 7, 0, 3, 6, 1, 8, 0, 0, 8, 7, 2, 1, 0, 10, 5, 9, 8, 2, 4, 4, 6, 10, 9, 3, 9, 4, 5, 11, 10, 6, 7, 4, 5, 8, 4, 6, 9, 10, 7, 5, 3]),(134758400,[0, 2, 3, 5, 4, 1, 6, 2, 3, 1, 7, 0, 3, 6, 0, 8, 7, 2, 1, 8, 0, 1, 0, 10, 5, 9, 8, 2, 4, 4, 6, 10, 9, 3, 10, 6, 7, 11, 9, 4, 5, 4, 5, 8, 6, 4, 9, 10, 7, 5, 3]),(138412032,[0, 1, 2, 4, 5, 6, 3, 1, 2, 2, 7, 0, 5, 8, 0, 3, 1, 0, 6, 7, 8, 4, 2, 8, 0, 5, 6, 4, 3, 10, 8, 9, 7, 11, 10, 1, 9, 7, 9, 10, 11, 3, 4, 5, 6, 8, 7, 1, 9, 3, 5, 6, 4])]
theorem valid : table.all (fun e => (lines [132,258,8193,e.1]).length == e.2.length &&
    ok ((lines [132,258,8193,e.1]).zip e.2)) = true := by decide +kernel
theorem colourable (n : Nat) (h : n ∈ table.map Prod.fst) :
    EFL13Completion.Colorable (family [132,258,8193,n]) := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
  have v := Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid _ he)
  exact sound _ _ (by simpa only [beq_iff_eq] using v.1) v.2
end K8P31
