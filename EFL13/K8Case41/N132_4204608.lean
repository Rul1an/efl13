module
public import EFL13.Rank5Local.K8Node
public import EFL13.K8Case41.N132_4204608_299040
public import EFL13.K8Case41.N132_4204608_331792
public import EFL13.K8Case41.N132_4204608_394272
public import EFL13.K8Case41.N132_4204608_1180176
public import EFL13.K8Case41.N132_4204608_2163216
public import EFL13.K8Case41.N132_4204608_8519952
public import EFL13.K8Case41.N132_4204608_8916994
public import EFL13.K8Case41.N132_4204608_9043969
public import EFL13.K8Case41.N132_4204608_10486786
public import EFL13.K8Case41.N132_4204608_10518529
public import EFL13.K8Case41.N132_4204608_50331906
public import EFL13.K8Case41.N132_4204608_134234384
public import EFL13.K8Case41.N132_4204608_134512641
@[expose] public section
namespace EFLK8Case41.N132_4204608
open Finset EFLK8Rows EFLK8Rows.Matchings EFLK8Transport EFLK8Second EFLK8Node EFLK8Packing EFLMask
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
def pre : List Nat := [132, 4204608]
def cs : List Nat := [299040, 331792, 394272, 1180176, 2163216, 8519952, 8916994, 9043969, 10486786, 10518529, 50331906, 134234384, 134512641]
def routes : List Entry := [(299040, 299040, 16434824),(331792, 331792, 16434824),(394272, 394272, 16434824),(544800, 299040, 16406152),(593928, 331792, 16406152),(655904, 394272, 16406152),(1069072, 394272, 14599361),(1085448, 394272, 14570689),(1180176, 1180176, 16434824),(1180680, 1180176, 16406152),(2114592, 331792, 14599361),(2130464, 331792, 14570689),(2163216, 2163216, 16434824),(2163720, 2163216, 16406152),(8519952, 8519952, 16434824),(8916994, 8916994, 16434824),(9043969, 9043969, 16434824),(10486786, 10486786, 16434824),(10518529, 10518529, 16434824),(16810272, 8916994, 14599361),(16843024, 10486786, 14599361),(17367041, 10518529, 14599361),(17826818, 8519952, 14599361),(17858561, 9043969, 14599361),(33685768, 8519952, 16406152),(33820674, 8916994, 16406152),(33947649, 9043969, 16406152),(35652098, 10486786, 16406152),(35667969, 10518529, 16406152),(50331906, 50331906, 16434824),(67125536, 8916994, 14570689),(67174664, 10486786, 14570689),(67436545, 10518529, 14570689),(68157954, 8519952, 14570689),(68173825, 9043969, 14570689),(75497730, 50331906, 16406152),(134234384, 134234384, 16434824),(134250760, 134234384, 16406152),(134480898, 134234384, 14599361),(134512641, 134512641, 16434824),(134742530, 134234384, 14570689),(134758401, 134512641, 16406152)]
theorem valid : routes.all (EFLK8Node.good pre cs) = true := by decide +kernel
theorem child (c : Nat) (hc : c ∈ cs) : Done (pre ++ [c]) := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact EFLK8Case41.N132_4204608_299040.complete
  · exact EFLK8Case41.N132_4204608_331792.complete
  · exact EFLK8Case41.N132_4204608_394272.complete
  · exact EFLK8Case41.N132_4204608_1180176.complete
  · exact EFLK8Case41.N132_4204608_2163216.complete
  · exact EFLK8Case41.N132_4204608_8519952.complete
  · exact EFLK8Case41.N132_4204608_8916994.complete
  · exact EFLK8Case41.N132_4204608_9043969.complete
  · exact EFLK8Case41.N132_4204608_10486786.complete
  · exact EFLK8Case41.N132_4204608_10518529.complete
  · exact EFLK8Case41.N132_4204608_50331906.complete
  · exact EFLK8Case41.N132_4204608_134234384.complete
  · exact EFLK8Case41.N132_4204608_134512641.complete
def gate (B : Matching) : Bool := decide ((decode 28 4204608).card ≤ B.card ∧ Disjoint (decode 28 132) B ∧ Disjoint (decode 28 4204608) B)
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
end EFLK8Case41.N132_4204608
