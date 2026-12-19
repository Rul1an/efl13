module
public import EFL13.Rank5Local.K8Node
@[expose] public section
namespace EFLK8Case41.N1_297024_544800
open Finset EFLK8Rows EFLK8Rows.Matchings EFLK8Transport EFLK8Second EFLK8Node EFLK8Packing EFLMask
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
def pre : List Nat := [1, 297024, 544800]
def cs : List Nat := [1180176, 1180680, 8519952, 8520708, 10485904, 10486786, 134226448]
def routes : List Entry := [(1180176, 1180176, 16434824),(1180680, 1180680, 16434824),(2163216, 1180680, 16405704),(2163720, 1180176, 16405704),(8519952, 8519952, 16434824),(8520708, 8520708, 16434824),(10485904, 10485904, 16434824),(10486786, 10486786, 16434824),(16843024, 8520708, 16362248),(16843780, 8519952, 16362248),(17825936, 10486786, 16333128),(17826818, 10485904, 16333128),(33685768, 10485904, 16405704),(33686020, 10486786, 16405704),(35651720, 8519952, 16405704),(35652098, 8520708, 16405704),(50331780, 1180176, 16362248),(50331906, 1180680, 16362248),(67174664, 10486786, 16362248),(67174916, 10485904, 16362248),(68157576, 8520708, 16333128),(68157954, 8519952, 16333128),(75497604, 1180680, 16333128),(75497730, 1180176, 16333128),(134226448, 134226448, 16434824),(134226952, 134226448, 16405704),(138412164, 134226448, 16362248),(138412290, 134226448, 16333128)]
theorem valid : routes.all (EFLK8Node.good pre cs) = true := by decide +kernel
def colors : List (Nat × List (Fin 13)) := [(1180176,[0, 1, 2, 3, 7, 1, 4, 5, 3, 2, 3, 2, 1, 5, 0, 6, 7, 6, 8, 0, 4, 2, 0, 5, 0, 4, 9, 6, 8, 5, 7, 8, 4, 6, 3, 5, 4, 8, 3, 6, 1, 7, 9]),(1180680,[0, 1, 2, 3, 4, 5, 4, 5, 2, 1, 3, 6, 1, 2, 0, 6, 7, 9, 8, 7, 3, 7, 0, 0, 8, 4, 5, 3, 6, 5, 4, 6, 8, 10, 7, 5, 4, 6, 7, 1, 2, 9, 8]),(8519952,[0, 1, 2, 3, 4, 1, 4, 5, 3, 2, 3, 4, 6, 2, 0, 6, 7, 7, 6, 0, 5, 1, 0, 3, 9, 0, 5, 7, 8, 9, 8, 5, 6, 7, 4, 5, 9, 2, 7, 4, 8, 6, 1]),(8520708,[0, 1, 2, 3, 4, 5, 4, 5, 3, 1, 3, 2, 6, 1, 0, 6, 7, 7, 4, 9, 2, 5, 8, 0, 0, 8, 6, 3, 9, 8, 6, 2, 5, 7, 4, 5, 6, 1, 9, 4, 8, 2, 7]),(10485904,[0, 1, 2, 3, 6, 1, 4, 5, 3, 2, 3, 2, 4, 5, 0, 6, 7, 7, 6, 0, 5, 7, 8, 0, 4, 0, 8, 1, 9, 4, 8, 2, 5, 6, 3, 5, 4, 1, 3, 8, 7, 2, 6]),(10486786,[0, 1, 2, 3, 4, 5, 4, 5, 1, 2, 3, 6, 4, 2, 0, 6, 7, 8, 9, 0, 6, 5, 0, 1, 3, 7, 0, 1, 8, 7, 8, 9, 5, 10, 3, 5, 7, 2, 3, 4, 8, 6, 9]),(134226448,[0, 1, 2, 3, 4, 1, 4, 5, 3, 2, 3, 2, 5, 1, 0, 6, 7, 8, 9, 0, 7, 6, 0, 4, 5, 6, 0, 8, 7, 2, 7, 8, 9, 5, 3, 5, 7, 1, 3, 4, 6, 2, 8])]
theorem palette : colors.all (fun e => (lines (pre ++ [e.1])).length == e.2.length &&
    ok ((lines (pre ++ [e.1])).zip e.2)) = true := by decide +kernel
theorem child (c : Nat) (hc : c ∈ cs) : Done (pre ++ [c]) := by
  have eq : colors.map Prod.fst = cs := by decide +kernel
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (eq.symm ▸ hc)
  have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp palette _ he)
  exact leaf (by simp [pre]) (sound _ _ (by simpa only [beq_iff_eq] using both.1) both.2)
def gate (B : Matching) : Bool := decide ((decode 28 544800).card ≤ B.card ∧ Disjoint (decode 28 1) B ∧ Disjoint (decode 28 297024) B ∧ Disjoint (decode 28 544800) B)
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
end EFLK8Case41.N1_297024_544800
