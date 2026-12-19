module
public import EFL13.Rank5Local.K8Node
public import EFL13.K8Case41.N132_297024_544800
public import EFL13.K8Case41.N132_297024_593928
public import EFL13.K8Case41.N132_297024_655904
public import EFL13.K8Case41.N132_297024_2163720
public import EFL13.K8Case41.N132_297024_4206624
public import EFL13.K8Case41.N132_297024_4325664
public import EFL13.K8Case41.N132_297024_5373953
public import EFL13.K8Case41.N132_297024_6356993
public import EFL13.K8Case41.N132_297024_16786464
public import EFL13.K8Case41.N132_297024_50331906
public import EFL13.K8Case41.N132_297024_75497730
public import EFL13.K8Case41.N132_297024_75505665
@[expose] public section
namespace EFLK8Case41.N132_297024
open Finset EFLK8Rows EFLK8Rows.Matchings EFLK8Transport EFLK8Second EFLK8Node EFLK8Packing EFLMask
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
def pre : List Nat := [132, 297024]
def cs : List Nat := [544800, 593928, 655904, 2163720, 4206624, 4325664, 5373953, 6356993, 16786464, 50331906, 75497730, 75505665]
def routes : List Entry := [(544800, 544800, 16434824),(593928, 593928, 16434824),(655904, 655904, 16434824),(1069072, 655904, 16205392),(1180176, 544800, 16205392),(1180680, 593928, 16205392),(2114592, 593928, 14570689),(2163216, 593928, 13882393),(2163720, 2163720, 16434824),(4206624, 4206624, 16434824),(4325664, 4325664, 16434824),(5246978, 4325664, 14570689),(5373953, 5373953, 16434824),(6356993, 6356993, 16434824),(8400912, 4325664, 16205392),(8519952, 4206624, 16205392),(8916994, 5373953, 16205392),(9043969, 4325664, 13882393),(10486786, 6356993, 16205392),(16786464, 16786464, 16434824),(16843024, 16786464, 16205392),(17367041, 16786464, 9924691),(17826818, 16786464, 10154123),(33566728, 16786464, 14570689),(33685768, 16786464, 13882393),(35652098, 16786464, 12477122),(35667969, 16786464, 11788826),(50331906, 50331906, 16434824),(50339841, 50331906, 16205392),(67117600, 4325664, 12477122),(67125536, 5373953, 12477122),(67174664, 6356993, 12477122),(68157954, 4206624, 12477122),(68173825, 4325664, 10154123),(75497730, 75497730, 16434824),(75505665, 75505665, 16434824),(134226448, 5373953, 11788826),(134226952, 6356993, 11788826),(134234384, 4325664, 11788826),(134742530, 4325664, 9924691),(134758401, 4206624, 11788826),(138412290, 75505665, 16205392),(138420225, 75497730, 16205392)]
theorem valid : routes.all (EFLK8Node.good pre cs) = true := by decide +kernel
theorem child (c : Nat) (hc : c ∈ cs) : Done (pre ++ [c]) := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact EFLK8Case41.N132_297024_544800.complete
  · exact EFLK8Case41.N132_297024_593928.complete
  · exact EFLK8Case41.N132_297024_655904.complete
  · exact EFLK8Case41.N132_297024_2163720.complete
  · exact EFLK8Case41.N132_297024_4206624.complete
  · exact EFLK8Case41.N132_297024_4325664.complete
  · exact EFLK8Case41.N132_297024_5373953.complete
  · exact EFLK8Case41.N132_297024_6356993.complete
  · exact EFLK8Case41.N132_297024_16786464.complete
  · exact EFLK8Case41.N132_297024_50331906.complete
  · exact EFLK8Case41.N132_297024_75497730.complete
  · exact EFLK8Case41.N132_297024_75505665.complete
def gate (B : Matching) : Bool := decide ((decode 28 297024).card ≤ B.card ∧ Disjoint (decode 28 132) B ∧ Disjoint (decode 28 297024) B)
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
end EFLK8Case41.N132_297024
