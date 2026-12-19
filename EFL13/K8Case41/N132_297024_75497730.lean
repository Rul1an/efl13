module
public import EFL13.Rank5Local.K8Node
@[expose] public section
namespace EFLK8Case41.N132_297024_75497730
open Finset EFLK8Rows EFLK8Rows.Matchings EFLK8Transport EFLK8Second EFLK8Node EFLK8Packing EFLMask
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
def pre : List Nat := [132, 297024, 75497730]
def cs : List Nat := [544800, 593928, 655904, 1180176, 1180680, 2163720, 4206624, 5373953, 6356993, 16786464, 50339841, 138420225]
def routes : List Entry := [(544800, 544800, 16434824),(593928, 593928, 16434824),(655904, 655904, 16434824),(1069072, 655904, 14570689),(1180176, 1180176, 16434824),(1180680, 1180680, 16434824),(2114592, 593928, 14570689),(2163216, 1180680, 11788826),(2163720, 2163720, 16434824),(4206624, 4206624, 16434824),(5373953, 5373953, 16434824),(6356993, 6356993, 16434824),(16786464, 16786464, 16434824),(17367041, 16786464, 9924691),(33566728, 16786464, 14570689),(35667969, 16786464, 11788826),(50339841, 50339841, 16434824),(134226448, 5373953, 11788826),(134226952, 6356993, 11788826),(134758401, 4206624, 11788826),(138420225, 138420225, 16434824)]
theorem valid : routes.all (EFLK8Node.good pre cs) = true := by decide +kernel
def colors : List (Nat × List (Fin 13)) := [(544800,[0, 1, 2, 4, 5, 1, 3, 3, 4, 1, 2, 2, 3, 4, 7, 0, 6, 5, 7, 6, 0, 6, 7, 8, 5, 8, 0, 0, 9, 5, 3, 4, 6, 7, 8, 5, 6, 2, 4, 3, 1]),(593928,[0, 1, 2, 4, 3, 1, 7, 3, 4, 1, 2, 2, 1, 7, 3, 0, 5, 6, 9, 6, 0, 4, 6, 5, 8, 0, 5, 8, 0, 3, 7, 4, 9, 7, 5, 9, 6, 8, 4, 2, 3]),(655904,[0, 1, 2, 4, 5, 1, 2, 3, 4, 1, 2, 2, 3, 5, 6, 0, 6, 5, 7, 6, 0, 4, 9, 7, 3, 0, 7, 8, 0, 8, 4, 3, 9, 7, 9, 6, 8, 5, 3, 4, 1]),(1180176,[0, 1, 2, 4, 5, 1, 6, 3, 4, 1, 2, 5, 3, 6, 2, 0, 2, 6, 7, 1, 0, 5, 7, 3, 7, 0, 8, 4, 0, 7, 8, 9, 3, 7, 8, 9, 10, 4, 6, 3, 5]),(1180680,[0, 1, 2, 4, 3, 1, 5, 3, 4, 1, 2, 2, 6, 5, 7, 0, 5, 6, 7, 8, 0, 9, 8, 8, 3, 0, 6, 4, 0, 3, 7, 5, 9, 7, 5, 4, 6, 8, 3, 2, 1]),(2163720,[0, 1, 2, 4, 3, 1, 6, 3, 4, 1, 2, 2, 6, 5, 3, 0, 5, 6, 7, 5, 0, 4, 7, 7, 2, 0, 8, 8, 0, 3, 4, 7, 6, 7, 9, 6, 8, 5, 3, 4, 1]),(4206624,[0, 1, 2, 4, 3, 1, 2, 3, 4, 1, 2, 2, 1, 5, 3, 0, 5, 6, 7, 5, 0, 6, 7, 0, 7, 6, 8, 4, 0, 4, 9, 8, 5, 9, 10, 4, 8, 6, 7, 5, 3]),(5373953,[0, 1, 2, 2, 1, 5, 6, 3, 4, 2, 1, 5, 6, 3, 4, 0, 6, 7, 3, 7, 0, 0, 7, 4, 8, 7, 8, 0, 5, 5, 3, 8, 4, 4, 8, 9, 5, 1, 2, 6, 3]),(6356993,[0, 1, 2, 2, 3, 1, 5, 3, 4, 1, 5, 5, 4, 3, 2, 0, 6, 7, 6, 8, 0, 0, 8, 9, 7, 8, 4, 0, 6, 3, 4, 5, 7, 4, 1, 5, 6, 7, 3, 2, 8]),(16786464,[0, 1, 2, 2, 5, 1, 6, 3, 4, 2, 5, 4, 3, 5, 1, 7, 5, 0, 0, 6, 8, 7, 0, 7, 0, 8, 4, 6, 3, 3, 8, 9, 4, 6, 1, 4, 3, 7, 2, 8, 9]),(50339841,[0, 1, 2, 2, 6, 1, 3, 3, 4, 2, 5, 5, 6, 1, 4, 6, 0, 7, 0, 3, 7, 8, 0, 4, 8, 5, 0, 7, 3, 4, 6, 9, 8, 4, 1, 7, 9, 5, 2, 8, 6]),(138420225,[0, 1, 2, 2, 1, 4, 3, 3, 4, 2, 5, 5, 6, 1, 3, 6, 8, 9, 7, 9, 6, 0, 7, 8, 7, 5, 0, 4, 0, 5, 3, 6, 7, 7, 3, 5, 2, 8, 6, 4, 1])]
theorem palette : colors.all (fun e => (lines (pre ++ [e.1])).length == e.2.length &&
    ok ((lines (pre ++ [e.1])).zip e.2)) = true := by decide +kernel
theorem child (c : Nat) (hc : c ∈ cs) : Done (pre ++ [c]) := by
  have eq : colors.map Prod.fst = cs := by decide +kernel
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (eq.symm ▸ hc)
  have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp palette _ he)
  exact leaf (by simp [pre]) (sound _ _ (by simpa only [beq_iff_eq] using both.1) both.2)
def gate (B : Matching) : Bool := decide ((decode 28 75497730).card ≤ B.card ∧ Disjoint (decode 28 132) B ∧ Disjoint (decode 28 297024) B ∧ Disjoint (decode 28 75497730) B)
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
end EFLK8Case41.N132_297024_75497730
