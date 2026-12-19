module
public import EFL13.Rank5Local.K8Node
@[expose] public section
namespace EFLK8Case41.N132_4204608_2163216
open Finset EFLK8Rows EFLK8Rows.Matchings EFLK8Transport EFLK8Second EFLK8Node EFLK8Packing EFLMask
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
def pre : List Nat := [132, 4204608, 2163216]
def cs : List Nat := [299040, 394272, 544800, 1180680, 8916994, 9043969, 16810272, 17826818, 17858561, 50331906, 75497730, 134250760, 134512641, 134758401]
def routes : List Entry := [(299040, 299040, 16434824),(394272, 394272, 16434824),(544800, 544800, 16434824),(1085448, 394272, 14570689),(1180680, 1180680, 16434824),(8916994, 8916994, 16434824),(9043969, 9043969, 16434824),(16810272, 16810272, 16434824),(17826818, 17826818, 16434824),(17858561, 17858561, 16434824),(33685768, 17826818, 14570689),(33820674, 16810272, 14570689),(33947649, 17858561, 14570689),(50331906, 50331906, 16434824),(67125536, 8916994, 14570689),(68173825, 9043969, 14570689),(75497730, 75497730, 16434824),(134250760, 134250760, 16434824),(134480898, 134250760, 14570689),(134512641, 134512641, 16434824),(134758401, 134758401, 16434824)]
theorem valid : routes.all (EFLK8Node.good pre cs) = true := by decide +kernel
def colors : List (Nat × List (Fin 13)) := [(299040,[0, 1, 2, 2, 4, 3, 5, 3, 1, 5, 4, 6, 3, 7, 2, 5, 8, 7, 8, 0, 4, 0, 6, 7, 0, 6, 2, 8, 1, 8, 4, 3, 5, 4, 6, 9, 5, 3, 1, 8, 7]),(394272,[0, 1, 2, 2, 4, 3, 6, 3, 1, 5, 4, 6, 5, 1, 2, 0, 9, 5, 6, 7, 0, 4, 7, 0, 7, 3, 1, 0, 8, 9, 8, 3, 5, 7, 3, 8, 5, 4, 2, 9, 6]),(544800,[0, 1, 2, 2, 4, 3, 6, 3, 1, 5, 4, 6, 3, 4, 2, 7, 0, 5, 8, 0, 8, 6, 7, 0, 8, 0, 7, 5, 1, 3, 4, 9, 7, 4, 5, 7, 6, 2, 1, 3, 8]),(1180680,[0, 1, 2, 2, 4, 3, 5, 3, 1, 5, 4, 4, 6, 1, 2, 0, 8, 6, 5, 7, 9, 4, 0, 7, 7, 8, 1, 0, 3, 6, 8, 9, 10, 10, 9, 7, 6, 3, 2, 8, 5]),(8916994,[0, 1, 2, 2, 1, 3, 6, 3, 4, 5, 6, 4, 3, 5, 2, 7, 0, 6, 8, 0, 1, 7, 0, 7, 0, 5, 8, 1, 4, 8, 4, 3, 7, 5, 6, 8, 4, 3, 2, 7, 9]),(9043969,[0, 1, 2, 2, 4, 3, 5, 3, 1, 5, 4, 5, 1, 2, 3, 0, 8, 7, 6, 0, 3, 9, 6, 0, 8, 6, 1, 7, 0, 7, 4, 6, 8, 6, 9, 7, 10, 4, 8, 2, 5]),(16810272,[0, 1, 2, 2, 1, 3, 6, 4, 3, 6, 5, 3, 4, 5, 1, 7, 0, 5, 0, 6, 7, 8, 2, 7, 0, 8, 2, 3, 4, 9, 8, 5, 7, 6, 5, 10, 8, 4, 1, 7, 9]),(17826818,[0, 1, 2, 2, 1, 3, 6, 3, 4, 5, 6, 4, 5, 2, 1, 7, 0, 6, 0, 3, 7, 1, 0, 5, 8, 3, 0, 7, 8, 8, 9, 4, 5, 5, 6, 8, 10, 2, 4, 7, 9]),(17858561,[0, 1, 2, 2, 4, 3, 5, 3, 1, 5, 4, 5, 4, 2, 3, 0, 8, 6, 0, 7, 6, 6, 8, 7, 8, 0, 1, 0, 7, 9, 6, 8, 5, 7, 8, 9, 5, 4, 2, 3, 1]),(50331906,[0, 1, 2, 2, 4, 3, 5, 3, 1, 5, 4, 4, 5, 7, 1, 9, 8, 0, 7, 3, 6, 8, 1, 0, 6, 7, 2, 0, 6, 4, 9, 3, 8, 7, 6, 9, 2, 3, 4, 8, 5]),(75497730,[0, 1, 2, 2, 1, 3, 4, 3, 6, 5, 4, 4, 5, 2, 1, 8, 5, 6, 7, 0, 1, 8, 9, 0, 6, 7, 7, 0, 3, 3, 9, 8, 5, 7, 3, 10, 2, 8, 5, 4, 6]),(134250760,[0, 1, 2, 2, 1, 3, 6, 4, 3, 6, 5, 5, 4, 1, 3, 7, 8, 0, 0, 6, 4, 0, 0, 2, 8, 7, 1, 5, 7, 8, 9, 10, 4, 6, 5, 7, 9, 2, 3, 4, 8]),(134512641,[0, 1, 2, 2, 4, 3, 5, 3, 1, 5, 4, 5, 6, 2, 1, 4, 7, 0, 7, 0, 6, 8, 9, 8, 6, 3, 0, 2, 7, 6, 4, 7, 5, 6, 9, 7, 5, 4, 1, 8, 3]),(134758401,[0, 1, 2, 2, 4, 3, 5, 3, 1, 5, 4, 5, 4, 2, 1, 7, 0, 6, 0, 8, 6, 0, 8, 6, 7, 2, 3, 9, 7, 7, 4, 8, 9, 4, 7, 1, 9, 8, 6, 3, 5])]
theorem palette : colors.all (fun e => (lines (pre ++ [e.1])).length == e.2.length &&
    ok ((lines (pre ++ [e.1])).zip e.2)) = true := by decide +kernel
theorem child (c : Nat) (hc : c ∈ cs) : Done (pre ++ [c]) := by
  have eq : colors.map Prod.fst = cs := by decide +kernel
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (eq.symm ▸ hc)
  have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp palette _ he)
  exact leaf (by simp [pre]) (sound _ _ (by simpa only [beq_iff_eq] using both.1) both.2)
def gate (B : Matching) : Bool := decide ((decode 28 2163216).card ≤ B.card ∧ Disjoint (decode 28 132) B ∧ Disjoint (decode 28 4204608) B ∧ Disjoint (decode 28 2163216) B)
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
end EFLK8Case41.N132_4204608_2163216
