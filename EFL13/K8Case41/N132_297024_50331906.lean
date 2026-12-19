module
public import EFL13.Rank5Local.K8Node
@[expose] public section
namespace EFLK8Case41.N132_297024_50331906
open Finset EFLK8Rows EFLK8Rows.Matchings EFLK8Transport EFLK8Second EFLK8Node EFLK8Packing EFLMask
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
def pre : List Nat := [132, 297024, 50331906]
def cs : List Nat := [544800, 593928, 655904, 1180176, 1180680, 2163720, 4206624, 5373953, 6356993, 8400912, 75505665, 138420225]
def routes : List Entry := [(544800, 544800, 16434824),(593928, 593928, 16434824),(655904, 655904, 16434824),(1069072, 655904, 14570689),(1180176, 1180176, 16434824),(1180680, 1180680, 16434824),(2114592, 593928, 14570689),(2163216, 1180680, 11788826),(2163720, 2163720, 16434824),(4206624, 4206624, 16434824),(5373953, 5373953, 16434824),(6356993, 6356993, 16434824),(8400912, 8400912, 16434824),(9043969, 8400912, 11788826),(67117600, 8400912, 14570689),(68173825, 8400912, 9924691),(75505665, 75505665, 16434824),(134226448, 5373953, 11788826),(134226952, 6356993, 11788826),(134758401, 4206624, 11788826),(138420225, 138420225, 16434824)]
theorem valid : routes.all (EFLK8Node.good pre cs) = true := by decide +kernel
def colors : List (Nat × List (Fin 13)) := [(544800,[0, 1, 2, 6, 1, 4, 3, 3, 4, 1, 2, 4, 3, 5, 6, 0, 2, 5, 6, 8, 0, 7, 8, 5, 2, 0, 8, 7, 0, 7, 3, 6, 4, 7, 9, 6, 8, 4, 1, 3, 5]),(593928,[0, 1, 2, 6, 5, 1, 3, 3, 4, 1, 2, 2, 3, 4, 5, 0, 4, 7, 7, 6, 0, 6, 5, 6, 8, 0, 8, 7, 0, 5, 8, 3, 4, 5, 1, 8, 7, 4, 3, 9, 2]),(655904,[0, 1, 2, 2, 7, 1, 5, 3, 4, 1, 2, 4, 3, 5, 6, 0, 6, 8, 5, 6, 0, 7, 6, 8, 7, 4, 0, 0, 3, 8, 3, 5, 9, 5, 8, 9, 3, 2, 7, 1, 4]),(1180176,[0, 1, 2, 2, 5, 1, 7, 3, 4, 1, 2, 4, 3, 5, 6, 0, 8, 7, 7, 6, 0, 6, 4, 3, 8, 5, 0, 0, 3, 4, 9, 8, 7, 5, 8, 7, 9, 2, 6, 1, 4]),(1180680,[0, 1, 2, 7, 3, 1, 6, 3, 4, 1, 2, 2, 6, 4, 5, 0, 5, 8, 7, 5, 0, 5, 6, 3, 9, 0, 4, 8, 0, 8, 9, 7, 3, 9, 8, 7, 2, 3, 4, 1, 6]),(2163720,[0, 1, 2, 2, 6, 5, 3, 3, 4, 1, 2, 6, 3, 1, 5, 0, 4, 5, 5, 7, 0, 7, 6, 7, 8, 0, 4, 8, 0, 8, 6, 7, 3, 7, 9, 8, 6, 2, 1, 3, 4]),(4206624,[0, 1, 2, 6, 5, 1, 2, 3, 4, 1, 2, 4, 3, 5, 6, 0, 8, 5, 7, 8, 0, 6, 7, 0, 7, 8, 3, 4, 0, 4, 7, 8, 5, 7, 6, 4, 9, 5, 3, 1, 2]),(5373953,[0, 1, 2, 2, 3, 4, 8, 3, 4, 6, 1, 5, 1, 2, 3, 0, 6, 7, 1, 0, 9, 0, 5, 8, 5, 7, 4, 8, 0, 7, 9, 6, 4, 4, 8, 6, 9, 2, 7, 5, 3]),(6356993,[0, 1, 2, 2, 1, 4, 5, 3, 4, 1, 5, 5, 6, 3, 2, 6, 0, 7, 3, 6, 0, 7, 0, 8, 8, 0, 8, 7, 4, 7, 3, 9, 5, 8, 7, 5, 2, 4, 1, 3, 6]),(8400912,[0, 1, 2, 2, 5, 1, 7, 3, 4, 1, 2, 6, 3, 5, 4, 0, 8, 7, 6, 7, 0, 6, 7, 0, 3, 6, 5, 8, 0, 3, 4, 8, 9, 10, 8, 4, 9, 2, 3, 1, 5]),(75505665,[0, 1, 2, 2, 1, 4, 3, 3, 4, 6, 5, 5, 6, 2, 1, 8, 6, 4, 0, 8, 7, 1, 0, 8, 0, 7, 9, 7, 3, 5, 3, 8, 4, 7, 3, 9, 8, 4, 2, 6, 5]),(138420225,[0, 1, 2, 2, 1, 4, 3, 3, 4, 5, 6, 5, 6, 1, 3, 4, 7, 8, 6, 8, 7, 0, 7, 1, 5, 0, 8, 2, 0, 7, 3, 4, 6, 6, 3, 9, 7, 8, 2, 5, 4])]
theorem palette : colors.all (fun e => (lines (pre ++ [e.1])).length == e.2.length &&
    ok ((lines (pre ++ [e.1])).zip e.2)) = true := by decide +kernel
theorem child (c : Nat) (hc : c ∈ cs) : Done (pre ++ [c]) := by
  have eq : colors.map Prod.fst = cs := by decide +kernel
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (eq.symm ▸ hc)
  have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp palette _ he)
  exact leaf (by simp [pre]) (sound _ _ (by simpa only [beq_iff_eq] using both.1) both.2)
def gate (B : Matching) : Bool := decide ((decode 28 50331906).card ≤ B.card ∧ Disjoint (decode 28 132) B ∧ Disjoint (decode 28 297024) B ∧ Disjoint (decode 28 50331906) B)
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
end EFLK8Case41.N132_297024_50331906
