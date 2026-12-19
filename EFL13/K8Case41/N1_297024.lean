module
public import EFL13.Rank5Local.K8Node
public import EFL13.K8Case41.N1_297024_544800
public import EFL13.K8Case41.N1_297024_593928
public import EFL13.K8Case41.N1_297024_1180176
public import EFL13.K8Case41.N1_297024_1180680
public import EFL13.K8Case41.N1_297024_10485904
public import EFL13.K8Case41.N1_297024_134226448
@[expose] public section
namespace EFLK8Case41.N1_297024
open Finset EFLK8Rows EFLK8Rows.Matchings EFLK8Transport EFLK8Second EFLK8Node EFLK8Packing EFLMask
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
def pre : List Nat := [1, 297024]
def cs : List Nat := [544800, 593928, 1180176, 1180680, 10485904, 134226448]
def routes : List Entry := [(544800, 544800, 16434824),(593928, 593928, 16434824),(655904, 593928, 14599809),(1069072, 593928, 16405704),(1180176, 1180176, 16434824),(1180680, 1180680, 16434824),(2114592, 593928, 14570689),(2163216, 1180680, 16405704),(2163720, 1180176, 16405704),(4206624, 544800, 16431240),(4263940, 593928, 16431240),(4325664, 593928, 14596225),(5246978, 593928, 16373000),(6291616, 593928, 14537985),(8400912, 593928, 16394952),(8519952, 1180176, 16431240),(8520708, 1180680, 16431240),(8916994, 593928, 16362248),(10485904, 10485904, 16434824),(10486786, 10485904, 16336712),(16786464, 593928, 14559937),(16843024, 1180680, 16394952),(16843780, 1180176, 16394952),(17301664, 593928, 14527233),(17825936, 10485904, 16431240),(17826818, 10485904, 16333128),(33566728, 593928, 16336712),(33574916, 593928, 16333128),(33685768, 10485904, 16405704),(33686020, 10485904, 16394952),(35651720, 1180176, 16373000),(35652098, 1180680, 16373000),(50331780, 1180176, 16362248),(50331906, 1180680, 16362248),(67117600, 593928, 14501697),(67125536, 593928, 14498113),(67174664, 10485904, 16373000),(67174916, 10485904, 16362248),(68157576, 1180680, 16336712),(68157954, 1180176, 16336712),(75497604, 1180680, 16333128),(75497730, 1180176, 16333128),(134226448, 134226448, 16434824),(134226952, 134226448, 16405704),(134234384, 134226448, 16431240),(134235140, 134226448, 16394952),(134742152, 134226448, 16373000),(134742530, 134226448, 16336712),(138412164, 134226448, 16362248),(138412290, 134226448, 16333128)]
theorem valid : routes.all (EFLK8Node.good pre cs) = true := by decide +kernel
theorem child (c : Nat) (hc : c ∈ cs) : Done (pre ++ [c]) := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact EFLK8Case41.N1_297024_544800.complete
  · exact EFLK8Case41.N1_297024_593928.complete
  · exact EFLK8Case41.N1_297024_1180176.complete
  · exact EFLK8Case41.N1_297024_1180680.complete
  · exact EFLK8Case41.N1_297024_10485904.complete
  · exact EFLK8Case41.N1_297024_134226448.complete
def gate (B : Matching) : Bool := decide ((decode 28 297024).card ≤ B.card ∧ Disjoint (decode 28 1) B ∧ Disjoint (decode 28 297024) B)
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
end EFLK8Case41.N1_297024
