module
public import EFL13.Rank5Local.K8Node
@[expose] public section
namespace EFLK8Case41.N132_50331906_394272
open Finset EFLK8Rows EFLK8Rows.Matchings EFLK8Transport EFLK8Second EFLK8Node EFLK8Packing EFLMask
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
def pre : List Nat := [132, 50331906, 394272]
def cs : List Nat := [542784, 590400, 593928, 1069072, 1085448, 2115600, 4204608, 8400912, 75505665, 138420225]
def routes : List Entry := [(542784, 542784, 16434824),(590400, 590400, 16434824),(593928, 593928, 16434824),(1069072, 1069072, 16434824),(1081920, 593928, 14570010),(1085448, 1085448, 16434824),(2115600, 2115600, 16434824),(2131976, 1069072, 9925825),(2163216, 542784, 9925825),(4204608, 4204608, 16434824),(6356993, 4204608, 14570010),(8400912, 8400912, 16434824),(10518529, 8400912, 11788371),(67119112, 8400912, 9925825),(68173825, 8400912, 14570010),(75505665, 75505665, 16434824),(134226448, 4204608, 9925825),(134758401, 4204608, 11788371),(138420225, 138420225, 16434824)]
theorem valid : routes.all (EFLK8Node.good pre cs) = true := by decide +kernel
def colors : List (Nat × List (Fin 13)) := [(542784,[0, 1, 2, 3, 4, 1, 2, 4, 3, 5, 6, 2, 1, 4, 5, 0, 5, 6, 8, 6, 0, 1, 7, 3, 7, 7, 0, 0, 8, 3, 8, 6, 4, 7, 9, 6, 8, 2, 4, 5, 3]),(590400,[0, 1, 2, 3, 4, 1, 2, 4, 1, 5, 2, 2, 3, 1, 5, 0, 5, 6, 7, 6, 0, 7, 4, 3, 8, 0, 6, 7, 0, 8, 3, 9, 4, 7, 10, 6, 9, 4, 8, 5, 3]),(593928,[0, 1, 2, 3, 4, 1, 2, 4, 1, 5, 3, 2, 3, 1, 5, 0, 6, 7, 7, 5, 0, 4, 7, 8, 2, 8, 0, 0, 6, 5, 4, 3, 8, 5, 8, 9, 10, 6, 3, 7, 4]),(1069072,[0, 1, 2, 3, 4, 1, 2, 4, 6, 5, 2, 5, 3, 4, 6, 0, 8, 6, 7, 5, 0, 7, 1, 3, 7, 0, 3, 8, 0, 6, 4, 8, 9, 2, 9, 6, 8, 5, 1, 7, 4]),(1085448,[0, 1, 2, 3, 4, 1, 2, 4, 1, 5, 3, 2, 3, 4, 5, 0, 8, 7, 5, 6, 0, 6, 8, 7, 8, 0, 7, 6, 0, 8, 5, 3, 4, 5, 8, 7, 6, 4, 3, 1, 2]),(2115600,[0, 1, 2, 3, 4, 1, 2, 4, 7, 5, 6, 5, 1, 4, 2, 0, 2, 6, 5, 3, 0, 8, 6, 9, 7, 3, 0, 0, 8, 9, 4, 5, 7, 7, 9, 1, 5, 8, 6, 3, 4]),(4204608,[0, 1, 2, 3, 4, 5, 1, 2, 5, 1, 3, 6, 3, 5, 2, 0, 4, 7, 6, 7, 0, 6, 7, 0, 6, 8, 8, 4, 0, 7, 8, 4, 3, 8, 9, 4, 7, 1, 3, 5, 2]),(8400912,[0, 1, 2, 3, 4, 2, 1, 2, 5, 1, 3, 6, 3, 5, 4, 7, 5, 0, 0, 6, 7, 4, 0, 0, 8, 9, 8, 7, 5, 6, 3, 7, 4, 4, 1, 8, 7, 9, 2, 3, 6]),(75505665,[0, 1, 2, 3, 4, 2, 5, 2, 6, 1, 3, 5, 6, 1, 7, 8, 0, 9, 0, 7, 3, 7, 8, 4, 2, 0, 5, 4, 6, 5, 3, 8, 4, 4, 9, 5, 7, 6, 1, 3, 8]),(138420225,[0, 1, 2, 3, 4, 2, 5, 2, 1, 4, 3, 5, 6, 4, 1, 7, 6, 0, 0, 9, 10, 8, 0, 7, 2, 0, 7, 6, 3, 5, 8, 4, 9, 4, 8, 9, 5, 1, 7, 3, 6])]
theorem palette : colors.all (fun e => (lines (pre ++ [e.1])).length == e.2.length &&
    ok ((lines (pre ++ [e.1])).zip e.2)) = true := by decide +kernel
theorem child (c : Nat) (hc : c ∈ cs) : Done (pre ++ [c]) := by
  have eq : colors.map Prod.fst = cs := by decide +kernel
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (eq.symm ▸ hc)
  have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp palette _ he)
  exact leaf (by simp [pre]) (sound _ _ (by simpa only [beq_iff_eq] using both.1) both.2)
def gate (B : Matching) : Bool := decide ((decode 28 394272).card ≤ B.card ∧ Disjoint (decode 28 132) B ∧ Disjoint (decode 28 50331906) B ∧ Disjoint (decode 28 394272) B)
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
end EFLK8Case41.N132_50331906_394272
