module
public import EFL13.Rank5Local.K8Node
public import EFL13.K8Case41.N132_50331906_297024
public import EFL13.K8Case41.N132_50331906_299040
public import EFL13.K8Case41.N132_50331906_394272
public import EFL13.K8Case41.N132_50331906_4204608
public import EFL13.K8Case41.N132_50331906_75505665
@[expose] public section
namespace EFLK8Case41.N132_50331906
open Finset EFLK8Rows EFLK8Rows.Matchings EFLK8Transport EFLK8Second EFLK8Node EFLK8Packing EFLMask
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
def pre : List Nat := [132, 50331906]
def cs : List Nat := [297024, 299040, 394272, 4204608, 75505665]
def routes : List Entry := [(297024, 297024, 16434824),(299040, 299040, 16434824),(328768, 297024, 16205448),(331792, 299040, 16205448),(394272, 394272, 16434824),(395280, 394272, 16205448),(542784, 299040, 14571144),(544800, 297024, 14571144),(590400, 394272, 14571144),(593928, 394272, 12478088),(655904, 297024, 12478088),(657416, 299040, 12478088),(1066048, 299040, 13883016),(1069072, 297024, 13883016),(1081920, 394272, 13883016),(1085448, 394272, 11789960),(1180176, 297024, 11789960),(1180680, 299040, 11789960),(2114592, 394272, 10155656),(2115600, 394272, 9926280),(2130464, 299040, 10155656),(2131976, 297024, 10155656),(2163216, 299040, 9926280),(2163720, 297024, 9926280),(4204608, 4204608, 16434824),(4206624, 4204608, 14571144),(5373953, 4204608, 16433690),(6356993, 4204608, 14570010),(8397888, 4204608, 16205448),(8400912, 4204608, 13883016),(9043969, 4204608, 16204314),(10518529, 4204608, 13881882),(67117600, 4204608, 12478088),(67119112, 4204608, 10155656),(67436545, 4204608, 12476954),(68173825, 4204608, 10154522),(75505665, 75505665, 16434824),(134226448, 4204608, 11789960),(134226952, 4204608, 9926280),(134512641, 4204608, 11788826),(134758401, 4204608, 9925146),(138420225, 75505665, 16205448)]
theorem valid : routes.all (EFLK8Node.good pre cs) = true := by decide +kernel
theorem child (c : Nat) (hc : c ∈ cs) : Done (pre ++ [c]) := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact EFLK8Case41.N132_50331906_297024.complete
  · exact EFLK8Case41.N132_50331906_299040.complete
  · exact EFLK8Case41.N132_50331906_394272.complete
  · exact EFLK8Case41.N132_50331906_4204608.complete
  · exact EFLK8Case41.N132_50331906_75505665.complete
def gate (B : Matching) : Bool := decide ((decode 28 50331906).card ≤ B.card ∧ Disjoint (decode 28 132) B ∧ Disjoint (decode 28 50331906) B)
theorem covered : catalogue.all (fun B => !gate B || (routes.map Prod.fst).contains (mask B)) = true := by decide +kernel
theorem complete : Done pre := by
  apply node (by decide +kernel) routes cs valid _ child
  intro w tail ok
  let ms := pre ++ w :: tail
  let B := bits ms 2
  have eq : B = decode 28 w := rfl
  have eligible : gate B = true := by
    apply decide_eq_true
    exact ⟨ok.sorted (show (1 : Fin 4) ≤ 2 by decide),ok.separate 0 2 (by decide),ok.separate 1 2 (by decide)⟩
  have hit := List.all_eq_true.mp covered B (covers ms ok 2)
  rw [eligible] at hit
  have bound : w < 2 ^ 28 := ok.bounded 2
  simpa only [Bool.not_true,Bool.false_or,List.contains_iff_mem,eq,mask_decode bound] using hit
end EFLK8Case41.N132_50331906
