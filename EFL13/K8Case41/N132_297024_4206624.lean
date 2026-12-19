module
public import EFL13.Rank5Local.K8Node
@[expose] public section
namespace EFLK8Case41.N132_297024_4206624
open Finset EFLK8Rows EFLK8Rows.Matchings EFLK8Transport EFLK8Second EFLK8Node EFLK8Packing EFLMask
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
def pre : List Nat := [132, 297024, 4206624]
def cs : List Nat := [1180176, 1180680, 2163216, 2163720, 8519952, 9043969, 10486786, 16843024, 17367041, 17826818, 50331906, 75497730, 134234384, 134758401]
def routes : List Entry := [(1180176, 1180176, 16434824),(1180680, 1180680, 16434824),(2163216, 2163216, 16434824),(2163720, 2163720, 16434824),(8519952, 8519952, 16434824),(9043969, 9043969, 16434824),(10486786, 10486786, 16434824),(16843024, 16843024, 16434824),(17367041, 17367041, 16434824),(17826818, 17826818, 16434824),(33685768, 17826818, 14570689),(35652098, 16843024, 14570689),(35667969, 17367041, 14570689),(50331906, 50331906, 16434824),(67174664, 10486786, 14570689),(68157954, 8519952, 14570689),(68173825, 9043969, 14570689),(75497730, 75497730, 16434824),(134234384, 134234384, 16434824),(134742530, 134234384, 14570689),(134758401, 134758401, 16434824)]
theorem valid : routes.all (EFLK8Node.good pre cs) = true := by decide +kernel
def colors : List (Nat × List (Fin 13)) := [(1180176,[0, 1, 2, 5, 3, 1, 2, 2, 1, 3, 5, 3, 6, 4, 5, 0, 7, 4, 4, 7, 0, 6, 6, 7, 1, 3, 9, 0, 8, 8, 4, 7, 6, 6, 8, 5, 9, 7, 2, 4, 10]),(1180680,[0, 1, 2, 5, 3, 1, 6, 2, 1, 3, 4, 3, 6, 4, 5, 4, 7, 0, 0, 5, 0, 6, 8, 7, 1, 9, 7, 2, 0, 7, 5, 8, 3, 6, 7, 5, 9, 2, 3, 4, 8]),(2163216,[0, 1, 2, 3, 6, 1, 5, 2, 5, 3, 6, 5, 3, 4, 2, 0, 7, 4, 4, 8, 0, 6, 9, 0, 7, 1, 3, 0, 8, 8, 4, 5, 7, 6, 9, 5, 8, 2, 7, 1, 4]),(2163720,[0, 1, 2, 3, 5, 1, 7, 2, 7, 3, 6, 5, 3, 4, 2, 6, 7, 0, 0, 1, 0, 6, 4, 10, 3, 4, 8, 5, 0, 8, 9, 6, 10, 4, 8, 5, 6, 2, 7, 9, 1]),(8519952,[0, 1, 2, 3, 5, 1, 2, 4, 1, 3, 5, 2, 4, 5, 1, 0, 6, 8, 3, 8, 4, 0, 0, 6, 7, 0, 7, 6, 2, 7, 3, 8, 4, 7, 9, 10, 5, 6, 4, 3, 8]),(9043969,[0, 1, 2, 3, 4, 1, 6, 2, 6, 3, 5, 5, 4, 7, 1, 7, 4, 0, 0, 7, 9, 0, 6, 8, 5, 8, 3, 2, 0, 9, 6, 5, 7, 6, 8, 5, 2, 3, 4, 7, 1]),(10486786,[0, 1, 2, 3, 4, 1, 7, 2, 5, 3, 4, 4, 3, 6, 1, 7, 5, 0, 0, 6, 0, 6, 7, 9, 8, 2, 5, 8, 0, 3, 6, 7, 9, 6, 1, 5, 2, 8, 7, 3, 4]),(16843024,[0, 1, 2, 4, 3, 1, 2, 2, 1, 3, 4, 6, 4, 5, 3, 0, 9, 8, 5, 8, 0, 6, 0, 6, 7, 1, 7, 5, 0, 7, 9, 4, 8, 7, 9, 4, 5, 6, 3, 8, 2]),(17367041,[0, 1, 2, 3, 6, 1, 2, 2, 4, 3, 5, 5, 4, 6, 1, 7, 4, 0, 0, 8, 3, 0, 6, 5, 7, 3, 7, 2, 0, 6, 8, 9, 5, 6, 9, 5, 10, 7, 4, 1, 8]),(17826818,[0, 1, 2, 3, 4, 1, 6, 2, 5, 3, 8, 4, 6, 5, 2, 0, 5, 7, 8, 7, 0, 6, 7, 0, 4, 1, 3, 9, 0, 3, 4, 7, 6, 6, 3, 5, 7, 4, 2, 8, 1]),(50331906,[0, 1, 2, 2, 3, 1, 6, 5, 1, 3, 4, 4, 5, 3, 2, 0, 7, 3, 8, 6, 0, 6, 7, 0, 4, 8, 1, 5, 0, 5, 8, 7, 4, 10, 4, 5, 9, 2, 7, 8, 6]),(75497730,[0, 1, 2, 3, 4, 1, 2, 5, 1, 3, 4, 4, 5, 1, 2, 0, 8, 6, 3, 7, 0, 6, 7, 0, 7, 6, 5, 8, 0, 7, 5, 3, 8, 7, 9, 5, 8, 6, 3, 2, 4]),(134234384,[0, 1, 2, 5, 3, 1, 2, 4, 1, 3, 6, 7, 4, 5, 2, 0, 9, 3, 7, 5, 0, 6, 0, 6, 7, 1, 0, 8, 4, 9, 3, 5, 8, 8, 6, 7, 5, 4, 2, 9, 3]),(134758401,[0, 1, 2, 2, 6, 1, 5, 5, 4, 3, 2, 3, 4, 6, 1, 7, 6, 0, 0, 8, 7, 0, 6, 8, 7, 3, 0, 4, 5, 9, 3, 7, 8, 4, 1, 5, 9, 7, 8, 2, 3])]
theorem palette : colors.all (fun e => (lines (pre ++ [e.1])).length == e.2.length &&
    ok ((lines (pre ++ [e.1])).zip e.2)) = true := by decide +kernel
theorem child (c : Nat) (hc : c ∈ cs) : Done (pre ++ [c]) := by
  have eq : colors.map Prod.fst = cs := by decide +kernel
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (eq.symm ▸ hc)
  have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp palette _ he)
  exact leaf (by simp [pre]) (sound _ _ (by simpa only [beq_iff_eq] using both.1) both.2)
def gate (B : Matching) : Bool := decide ((decode 28 4206624).card ≤ B.card ∧ Disjoint (decode 28 132) B ∧ Disjoint (decode 28 297024) B ∧ Disjoint (decode 28 4206624) B)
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
end EFLK8Case41.N132_297024_4206624
