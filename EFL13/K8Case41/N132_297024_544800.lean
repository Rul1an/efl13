module
public import EFL13.Rank5Local.K8Node
@[expose] public section
namespace EFLK8Case41.N132_297024_544800
open Finset EFLK8Rows EFLK8Rows.Matchings EFLK8Transport EFLK8Second EFLK8Node EFLK8Packing EFLMask
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
def pre : List Nat := [132, 297024, 544800]
def cs : List Nat := [1180176, 1180680, 2163720, 5373953, 6356993, 8519952, 10486786, 16843024, 50331906, 50339841, 75497730, 75505665, 138412290, 138420225]
def routes : List Entry := [(1180176, 1180176, 16434824),(1180680, 1180680, 16434824),(2163216, 1180680, 11788826),(2163720, 2163720, 16434824),(5373953, 5373953, 16434824),(6356993, 6356993, 16434824),(8519952, 8519952, 16434824),(10486786, 10486786, 16434824),(16843024, 16843024, 16434824),(17826818, 16843024, 9924691),(33685768, 16843024, 11788826),(35652098, 16843024, 14570689),(50331906, 50331906, 16434824),(50339841, 50339841, 16434824),(67174664, 10486786, 14570689),(68157954, 8519952, 14570689),(75497730, 75497730, 16434824),(75505665, 75505665, 16434824),(134226448, 5373953, 11788826),(134226952, 6356993, 11788826),(138412290, 138412290, 16434824),(138420225, 138420225, 16434824)]
theorem valid : routes.all (EFLK8Node.good pre cs) = true := by decide +kernel
def colors : List (Nat × List (Fin 13)) := [(1180176,[0, 1, 2, 2, 1, 5, 4, 4, 3, 6, 2, 3, 5, 4, 7, 0, 7, 8, 6, 8, 0, 3, 8, 0, 2, 1, 6, 7, 0, 3, 4, 5, 6, 6, 4, 9, 3, 7, 1, 8, 5]),(1180680,[0, 1, 2, 2, 1, 5, 4, 4, 5, 1, 7, 5, 3, 4, 6, 7, 0, 8, 0, 6, 3, 8, 8, 2, 7, 0, 0, 1, 3, 3, 4, 5, 6, 3, 4, 9, 5, 8, 6, 2, 7]),(2163720,[0, 1, 2, 2, 3, 5, 4, 4, 5, 1, 6, 5, 1, 6, 3, 0, 3, 8, 9, 6, 0, 8, 8, 2, 7, 0, 0, 7, 1, 3, 4, 5, 6, 6, 7, 9, 5, 8, 3, 2, 4]),(5373953,[0, 1, 2, 2, 1, 3, 4, 4, 5, 1, 2, 3, 4, 6, 5, 7, 0, 6, 7, 6, 4, 0, 5, 8, 8, 3, 0, 1, 7, 7, 8, 3, 6, 5, 8, 6, 3, 2, 7, 10, 9]),(6356993,[0, 1, 2, 2, 5, 3, 6, 4, 6, 5, 2, 3, 1, 5, 4, 7, 0, 6, 7, 1, 8, 0, 4, 3, 7, 8, 0, 1, 9, 3, 5, 8, 7, 5, 4, 9, 8, 2, 7, 6, 3]),(8519952,[0, 1, 2, 2, 1, 3, 4, 5, 4, 6, 2, 4, 3, 1, 2, 7, 0, 3, 0, 6, 5, 7, 8, 0, 5, 7, 0, 8, 6, 9, 7, 3, 5, 6, 5, 9, 7, 8, 1, 4, 3]),(10486786,[0, 1, 2, 2, 3, 4, 5, 4, 5, 6, 2, 3, 1, 4, 2, 7, 0, 6, 0, 4, 7, 5, 0, 9, 7, 1, 0, 3, 8, 8, 5, 6, 7, 5, 6, 1, 10, 3, 8, 7, 9]),(16843024,[0, 1, 2, 2, 1, 3, 4, 5, 4, 6, 2, 4, 3, 7, 1, 7, 9, 3, 0, 6, 5, 0, 6, 7, 5, 8, 0, 8, 3, 9, 7, 4, 5, 8, 5, 4, 9, 7, 1, 2, 6]),(50331906,[0, 1, 2, 6, 1, 4, 3, 4, 3, 5, 6, 3, 4, 1, 2, 0, 2, 5, 6, 8, 0, 7, 8, 5, 2, 0, 8, 7, 0, 7, 3, 6, 4, 7, 9, 6, 8, 4, 1, 3, 5]),(50339841,[0, 1, 2, 2, 1, 5, 7, 4, 5, 3, 6, 3, 4, 1, 2, 0, 8, 7, 0, 6, 4, 6, 7, 3, 8, 0, 5, 3, 0, 4, 8, 9, 6, 6, 8, 9, 5, 2, 1, 7, 4]),(75497730,[0, 1, 2, 4, 5, 1, 3, 2, 3, 4, 7, 3, 4, 1, 2, 0, 6, 5, 7, 6, 0, 6, 7, 8, 5, 8, 0, 0, 9, 5, 3, 4, 6, 7, 8, 5, 6, 2, 4, 3, 1]),(75505665,[0, 1, 2, 4, 5, 1, 2, 2, 1, 3, 5, 3, 4, 1, 2, 0, 5, 6, 0, 7, 4, 6, 7, 8, 3, 0, 6, 7, 0, 8, 3, 4, 9, 7, 6, 10, 9, 4, 8, 3, 5]),(138412290,[0, 1, 2, 4, 7, 5, 6, 5, 1, 4, 2, 3, 4, 1, 2, 0, 2, 6, 5, 3, 0, 8, 6, 9, 7, 3, 0, 0, 8, 9, 7, 4, 5, 7, 9, 1, 5, 8, 4, 6, 3]),(138420225,[0, 1, 2, 4, 1, 5, 6, 5, 6, 3, 2, 3, 4, 1, 2, 0, 2, 6, 0, 5, 7, 7, 8, 8, 3, 0, 7, 4, 0, 9, 8, 3, 5, 7, 8, 9, 5, 4, 3, 6, 1])]
theorem palette : colors.all (fun e => (lines (pre ++ [e.1])).length == e.2.length &&
    ok ((lines (pre ++ [e.1])).zip e.2)) = true := by decide +kernel
theorem child (c : Nat) (hc : c ∈ cs) : Done (pre ++ [c]) := by
  have eq : colors.map Prod.fst = cs := by decide +kernel
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (eq.symm ▸ hc)
  have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp palette _ he)
  exact leaf (by simp [pre]) (sound _ _ (by simpa only [beq_iff_eq] using both.1) both.2)
def gate (B : Matching) : Bool := decide ((decode 28 544800).card ≤ B.card ∧ Disjoint (decode 28 132) B ∧ Disjoint (decode 28 297024) B ∧ Disjoint (decode 28 544800) B)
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
end EFLK8Case41.N132_297024_544800
