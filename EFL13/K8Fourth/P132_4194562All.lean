module
public import EFL13.K8Third.T132_4194562
public import EFL13.K8Fourth.P132_4194562G00
public import EFL13.K8Fourth.P132_4194562G01
public import EFL13.K8Fourth.P132_4194562G02
public import EFL13.K8Fourth.P132_4194562G03
public import EFL13.K8Fourth.P132_4194562G04
@[expose] public section
namespace EFLK8Fourth.P132_4194562
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
theorem coversThird (t : Nat) (h : t ∈ EFLK8Third.T132_4194562.children) : Complete 132 4194562 t := by
  simp only [EFLK8Third.T132_4194562.children,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact N8720.complete
  · exact N8736.complete
  · exact N10304.complete
  · exact N17440.complete
  · exact N18448.complete
  · exact N18496.complete
  · exact N66064.complete
  · exact N66112.complete
  · exact N69640.complete
  · exact N297024.complete
  · exact N328768.complete
  · exact N331792.complete
  · exact N8389696.complete
  · exact N8396801.complete
  · exact N8396816.complete
  · exact N8396864.complete
  · exact N8397888.complete
  · exact N8421440.complete
  · exact N8425472.complete
  · exact N50331649.complete
  · exact N50339841.complete
  · exact N134218256.complete
  · exact N134225921.complete
  · exact N134225928.complete
  · exact N134226448.complete
  · exact N134234128.complete
  · exact N134235136.complete
end EFLK8Fourth.P132_4194562
