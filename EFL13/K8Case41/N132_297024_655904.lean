module
public import EFL13.Rank5Local.K8Node
@[expose] public section
namespace EFLK8Case41.N132_297024_655904
open Finset EFLK8Rows EFLK8Rows.Matchings EFLK8Transport EFLK8Second EFLK8Node EFLK8Packing EFLMask
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
def pre : List Nat := [132, 297024, 655904]
def cs : List Nat := [1069072, 2163720, 5246978, 6356993, 16843024, 50331906, 75497730, 75505665]
def routes : List Entry := [(1069072, 1069072, 16434824),(2163720, 2163720, 16434824),(5246978, 5246978, 16434824),(6356993, 6356993, 16434824),(8400912, 5246978, 13882393),(10486786, 6356993, 13882393),(16843024, 16843024, 16434824),(17826818, 16843024, 9924691),(33566728, 16843024, 12477122),(35667969, 16843024, 13882393),(50331906, 50331906, 16434824),(50339841, 50331906, 12477122),(67174664, 6356993, 12477122),(68173825, 5246978, 12477122),(75497730, 75497730, 16434824),(75505665, 75505665, 16434824),(134226952, 6356993, 9924691),(134234384, 5246978, 9924691),(138412290, 75505665, 12477122),(138420225, 75497730, 12477122)]
theorem valid : routes.all (EFLK8Node.good pre cs) = true := by decide +kernel
def colors : List (Nat × List (Fin 13)) := [(1069072,[0, 1, 2, 2, 1, 3, 4, 3, 5, 1, 6, 5, 3, 6, 2, 0, 4, 8, 7, 9, 0, 8, 8, 1, 0, 7, 7, 0, 4, 3, 4, 5, 6, 7, 4, 9, 3, 2, 8, 6, 5]),(2163720,[0, 1, 2, 2, 3, 1, 4, 6, 1, 4, 5, 5, 6, 7, 3, 4, 0, 8, 0, 9, 8, 6, 2, 2, 8, 0, 0, 7, 1, 3, 4, 5, 6, 9, 8, 10, 6, 7, 3, 4, 5]),(5246978,[0, 1, 2, 2, 1, 4, 5, 4, 3, 7, 2, 3, 5, 7, 1, 7, 0, 6, 6, 0, 0, 8, 6, 8, 2, 4, 5, 3, 0, 7, 8, 3, 6, 5, 4, 9, 3, 6, 7, 8, 1]),(6356993,[0, 1, 2, 2, 5, 3, 6, 4, 1, 5, 2, 3, 1, 4, 5, 7, 0, 6, 7, 4, 0, 0, 4, 8, 3, 7, 0, 8, 6, 8, 7, 9, 3, 5, 8, 6, 3, 2, 1, 7, 9]),(16843024,[0, 1, 2, 2, 1, 5, 6, 5, 4, 3, 2, 4, 3, 6, 1, 7, 0, 9, 0, 6, 8, 7, 4, 5, 3, 2, 8, 7, 0, 5, 9, 3, 8, 3, 5, 1, 9, 8, 6, 7, 4]),(50331906,[0, 1, 2, 2, 7, 1, 5, 4, 3, 5, 6, 3, 4, 1, 2, 0, 6, 8, 5, 6, 0, 7, 6, 8, 7, 4, 0, 0, 3, 8, 3, 5, 9, 5, 8, 9, 3, 2, 7, 1, 4]),(75497730,[0, 1, 2, 4, 5, 1, 2, 2, 3, 5, 6, 3, 4, 1, 2, 0, 6, 5, 7, 6, 0, 4, 9, 7, 3, 0, 7, 8, 0, 8, 4, 3, 9, 7, 9, 6, 8, 5, 3, 4, 1]),(75505665,[0, 1, 2, 4, 5, 3, 6, 2, 4, 1, 5, 3, 4, 1, 2, 0, 5, 6, 0, 1, 7, 8, 6, 7, 3, 7, 0, 0, 8, 3, 8, 4, 6, 7, 6, 9, 8, 2, 4, 3, 5])]
theorem palette : colors.all (fun e => (lines (pre ++ [e.1])).length == e.2.length &&
    ok ((lines (pre ++ [e.1])).zip e.2)) = true := by decide +kernel
theorem child (c : Nat) (hc : c ∈ cs) : Done (pre ++ [c]) := by
  have eq : colors.map Prod.fst = cs := by decide +kernel
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (eq.symm ▸ hc)
  have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp palette _ he)
  exact leaf (by simp [pre]) (sound _ _ (by simpa only [beq_iff_eq] using both.1) both.2)
def gate (B : Matching) : Bool := decide ((decode 28 655904).card ≤ B.card ∧ Disjoint (decode 28 132) B ∧ Disjoint (decode 28 297024) B ∧ Disjoint (decode 28 655904) B)
theorem covered : catalogue.all (fun B => !gate B || (routes.map Prod.fst).contains (mask B)) = true := by decide +kernel
theorem complete : Done pre := by
  apply node (by decide +kernel) routes cs valid _ child
  intro w tail ok
  let ms := pre ++ w :: tail
  let B := bits ms 3
  have eq : B = decode 28 w := rfl
  have eligible : gate B = true := by
    apply decide_eq_true
    exact ⟨ok.sorted (show (2 : Fin 4) ≤ 3 by decide),ok.separate 0 3 (by decide),ok.separate 1 3 (by decide),ok.separate 2 3 (by decide)⟩
  have hit := List.all_eq_true.mp covered B (covers ms ok 3)
  rw [eligible] at hit
  have bound : w < 2 ^ 28 := ok.bounded 3
  simpa only [Bool.not_true,Bool.false_or,List.contains_iff_mem,eq,mask_decode bound] using hit
end EFLK8Case41.N132_297024_655904
