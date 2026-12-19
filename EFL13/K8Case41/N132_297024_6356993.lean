module
public import EFL13.Rank5Local.K8Node
@[expose] public section
namespace EFLK8Case41.N132_297024_6356993
open Finset EFLK8Rows EFLK8Rows.Matchings EFLK8Transport EFLK8Second EFLK8Node EFLK8Packing EFLMask
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
def pre : List Nat := [132, 297024, 6356993]
def cs : List Nat := [544800, 655904, 1180176, 1180680, 8400912, 8519952, 8916994, 16786464, 17826818, 50331906, 75497730, 134226448, 134226952, 134234384]
def routes : List Entry := [(544800, 544800, 16434824),(655904, 655904, 16434824),(1069072, 655904, 14570689),(1180176, 1180176, 16434824),(1180680, 1180680, 16434824),(8400912, 8400912, 16434824),(8519952, 8519952, 16434824),(8916994, 8916994, 16434824),(16786464, 16786464, 16434824),(17826818, 17826818, 16434824),(33566728, 16786464, 14570689),(33685768, 17826818, 14570689),(50331906, 50331906, 16434824),(67117600, 8400912, 14570689),(67125536, 8916994, 14570689),(68157954, 8519952, 14570689),(75497730, 75497730, 16434824),(134226448, 134226448, 16434824),(134226952, 134226952, 16434824),(134234384, 134234384, 16434824),(134742530, 134234384, 14570689)]
theorem valid : routes.all (EFLK8Node.good pre cs) = true := by decide +kernel
def colors : List (Nat × List (Fin 13)) := [(544800,[0, 1, 2, 2, 7, 4, 3, 3, 1, 4, 2, 4, 1, 6, 5, 5, 0, 7, 6, 4, 0, 0, 3, 9, 5, 7, 6, 8, 0, 8, 9, 3, 6, 6, 9, 7, 8, 1, 3, 2, 5]),(655904,[0, 1, 2, 2, 5, 4, 3, 3, 1, 4, 2, 4, 1, 3, 5, 0, 8, 7, 0, 6, 8, 6, 7, 9, 0, 5, 3, 0, 6, 4, 9, 8, 7, 5, 4, 9, 7, 6, 8, 2, 1]),(1180176,[0, 1, 2, 2, 4, 5, 3, 3, 1, 4, 2, 4, 1, 3, 2, 7, 5, 0, 7, 9, 0, 6, 0, 0, 6, 7, 8, 6, 5, 4, 7, 3, 8, 6, 5, 4, 9, 8, 3, 7, 1]),(1180680,[0, 1, 2, 2, 4, 5, 3, 3, 1, 4, 2, 4, 1, 3, 5, 6, 7, 0, 0, 7, 6, 8, 0, 6, 8, 5, 3, 0, 7, 6, 8, 9, 10, 5, 8, 7, 2, 1, 4, 6, 9]),(8400912,[0, 1, 2, 2, 5, 4, 3, 3, 1, 4, 5, 6, 1, 5, 2, 0, 8, 7, 0, 7, 9, 6, 3, 7, 9, 0, 0, 8, 6, 4, 10, 3, 7, 4, 6, 7, 2, 1, 3, 8, 5]),(8519952,[0, 1, 2, 4, 1, 3, 5, 3, 6, 2, 4, 7, 4, 5, 2, 0, 9, 5, 0, 6, 7, 7, 1, 0, 3, 6, 8, 1, 0, 3, 5, 4, 8, 10, 5, 4, 6, 8, 2, 7, 3]),(8916994,[0, 1, 2, 2, 4, 3, 6, 3, 1, 4, 2, 4, 5, 7, 3, 0, 6, 7, 0, 9, 8, 8, 5, 0, 5, 7, 0, 1, 6, 4, 5, 8, 3, 5, 7, 6, 3, 1, 4, 2, 8]),(16786464,[0, 1, 2, 2, 5, 4, 3, 3, 1, 4, 2, 4, 6, 5, 1, 0, 9, 5, 7, 4, 0, 6, 8, 0, 8, 0, 3, 7, 6, 8, 9, 7, 5, 7, 1, 9, 6, 5, 8, 2, 3]),(17826818,[0, 1, 2, 2, 4, 3, 6, 3, 1, 7, 2, 4, 7, 5, 1, 0, 6, 7, 0, 8, 5, 8, 5, 0, 9, 3, 0, 4, 6, 4, 5, 8, 3, 5, 1, 6, 3, 7, 8, 2, 9]),(50331906,[0, 1, 2, 2, 1, 5, 3, 3, 6, 4, 2, 4, 5, 1, 3, 6, 0, 7, 4, 6, 0, 7, 0, 8, 8, 0, 8, 7, 5, 7, 4, 9, 3, 8, 7, 3, 2, 5, 1, 4, 6]),(75497730,[0, 1, 2, 2, 4, 1, 3, 3, 5, 4, 2, 4, 5, 1, 3, 0, 6, 7, 6, 8, 0, 0, 8, 9, 7, 8, 5, 0, 6, 4, 5, 3, 7, 5, 1, 3, 6, 7, 4, 2, 8]),(134226448,[0, 1, 2, 2, 5, 4, 3, 3, 1, 4, 5, 6, 1, 5, 3, 0, 7, 8, 6, 0, 8, 6, 7, 7, 0, 4, 0, 2, 1, 8, 3, 6, 5, 5, 4, 3, 9, 2, 8, 7, 6]),(134226952,[0, 1, 2, 2, 5, 4, 3, 3, 1, 4, 7, 4, 1, 5, 3, 6, 5, 0, 0, 6, 7, 0, 9, 8, 7, 2, 8, 6, 0, 5, 3, 8, 6, 7, 8, 3, 6, 1, 2, 4, 5]),(134234384,[0, 1, 2, 4, 1, 3, 6, 3, 5, 2, 4, 2, 4, 1, 3, 0, 9, 7, 0, 6, 7, 8, 6, 7, 0, 2, 5, 8, 0, 3, 5, 4, 8, 8, 5, 4, 3, 7, 9, 6, 1])]
theorem palette : colors.all (fun e => (lines (pre ++ [e.1])).length == e.2.length &&
    ok ((lines (pre ++ [e.1])).zip e.2)) = true := by decide +kernel
theorem child (c : Nat) (hc : c ∈ cs) : Done (pre ++ [c]) := by
  have eq : colors.map Prod.fst = cs := by decide +kernel
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (eq.symm ▸ hc)
  have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp palette _ he)
  exact leaf (by simp [pre]) (sound _ _ (by simpa only [beq_iff_eq] using both.1) both.2)
def gate (B : Matching) : Bool := decide ((decode 28 6356993).card ≤ B.card ∧ Disjoint (decode 28 132) B ∧ Disjoint (decode 28 297024) B ∧ Disjoint (decode 28 6356993) B)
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
end EFLK8Case41.N132_297024_6356993
