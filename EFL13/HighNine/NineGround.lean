module
public import EFL13.HighNine.NineData
@[expose] public section

namespace EFLOuterNine
open EFLOuter EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem candidate0 : gen anchors0 9 3 511 = candidates0 := by decide
theorem candidate1 : gen anchors1 9 3 511 = candidates1 := by decide

theorem covers0 :
    NFKernel.paired (fun ms => check representatives (anchors0 ++ ms))
      (Q6Kernel.choose 0 6 [] candidates0) witnesses0 = true := by decide

theorem covers1 :
    NFKernel.paired (fun ms => check representatives (anchors1 ++ ms))
      (Q6Kernel.choose 0 6 [] candidates1) witnesses1 = true := by decide

theorem mutation1 :
    NFKernel.paired (fun ms => check representatives (anchors1 ++ ms))
      (Q6Kernel.choose 0 6 [] candidates1) ((0,0) :: witnesses1.tail) = false := by decide

theorem omit1 :
    NFKernel.paired (fun ms => check representatives (anchors1 ++ ms))
      (Q6Kernel.choose 0 6 [] candidates1) witnesses1.dropLast = false := by decide

theorem masksFit :
    ∀ a ∈ representatives, ∀ b ∈ a, b < 8192 := by
  intro a ha b hb
  simp only [representatives, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem lit0 : checksPairs col0 = true ∧ checksColors col0 = true := by decide
theorem lit1 : checksPairs col1 = true ∧ checksColors col1 = true := by decide
theorem lit2 : checksPairs col2 = true ∧ checksColors col2 = true := by decide

end EFLOuterNine
