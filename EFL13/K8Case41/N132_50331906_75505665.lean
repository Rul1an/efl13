module
public import EFL13.Rank5Local.K8Node
@[expose] public section
namespace EFLK8Case41.N132_50331906_75505665
open Finset EFLK8Rows EFLK8Rows.Matchings EFLK8Transport EFLK8Second EFLK8Node EFLK8Packing EFLMask
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
def pre : List Nat := [132, 50331906, 75505665]
def cs : List Nat := [297024, 299040, 328768, 331792, 394272, 395280]
def routes : List Entry := [(297024, 297024, 16434824),(299040, 299040, 16434824),(328768, 328768, 16434824),(331792, 331792, 16434824),(394272, 394272, 16434824),(395280, 395280, 16434824),(542784, 299040, 14571144),(544800, 297024, 14571144),(590400, 394272, 14571144),(593928, 395280, 14571144),(655904, 328768, 14571144),(657416, 331792, 14571144),(1066048, 331792, 11789960),(1069072, 328768, 11789960),(1081920, 395280, 11789960),(1085448, 394272, 11789960),(1180176, 297024, 11789960),(1180680, 299040, 11789960),(2114592, 395280, 9926280),(2115600, 394272, 9926280),(2130464, 331792, 9926280),(2131976, 328768, 9926280),(2163216, 299040, 9926280),(2163720, 297024, 9926280)]
theorem valid : routes.all (EFLK8Node.good pre cs) = true := by decide +kernel
def colors : List (Nat × List (Fin 13)) := [(297024,[0, 1, 2, 3, 4, 6, 5, 5, 6, 2, 1, 2, 1, 4, 3, 8, 6, 4, 0, 8, 7, 1, 0, 8, 0, 7, 9, 7, 3, 5, 3, 8, 4, 7, 3, 9, 8, 4, 2, 6, 5]),(299040,[0, 1, 2, 3, 4, 2, 5, 5, 6, 1, 4, 2, 6, 1, 3, 6, 0, 7, 0, 3, 7, 8, 4, 0, 8, 0, 5, 7, 3, 4, 6, 8, 9, 4, 1, 7, 9, 5, 2, 6, 8]),(328768,[0, 1, 2, 3, 4, 5, 6, 5, 6, 1, 3, 2, 1, 4, 3, 4, 0, 7, 6, 8, 7, 0, 8, 1, 7, 5, 8, 2, 0, 7, 4, 3, 6, 6, 3, 7, 9, 8, 5, 2, 4]),(331792,[0, 1, 2, 3, 4, 2, 5, 5, 6, 1, 3, 2, 1, 4, 3, 6, 8, 9, 7, 6, 9, 0, 8, 7, 0, 7, 5, 4, 0, 5, 7, 3, 6, 7, 3, 5, 2, 8, 1, 6, 4]),(394272,[0, 1, 2, 3, 4, 2, 5, 5, 6, 1, 7, 2, 6, 1, 3, 8, 0, 9, 0, 7, 3, 7, 8, 4, 2, 0, 5, 4, 6, 5, 3, 8, 4, 4, 9, 5, 7, 6, 1, 3, 8]),(395280,[0, 1, 2, 3, 4, 2, 5, 5, 6, 4, 1, 2, 1, 4, 3, 7, 6, 0, 0, 9, 10, 8, 7, 0, 0, 2, 7, 6, 3, 5, 4, 8, 9, 4, 8, 9, 5, 1, 3, 7, 6])]
theorem palette : colors.all (fun e => (lines (pre ++ [e.1])).length == e.2.length &&
    ok ((lines (pre ++ [e.1])).zip e.2)) = true := by decide +kernel
theorem child (c : Nat) (hc : c ∈ cs) : Done (pre ++ [c]) := by
  have eq : colors.map Prod.fst = cs := by decide +kernel
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (eq.symm ▸ hc)
  have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp palette _ he)
  exact leaf (by simp [pre]) (sound _ _ (by simpa only [beq_iff_eq] using both.1) both.2)
def gate (B : Matching) : Bool := decide ((decode 28 75505665).card ≤ B.card ∧ Disjoint (decode 28 132) B ∧ Disjoint (decode 28 50331906) B ∧ Disjoint (decode 28 75505665) B)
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
end EFLK8Case41.N132_50331906_75505665
