module
public import EFL13.K8Third.T132_50331648
public import EFL13.K8Fourth.P132_50331648G00
public import EFL13.K8Fourth.P132_50331648G01
public import EFL13.K8Fourth.P132_50331648G02
public import EFL13.K8Fourth.P132_50331648G03
public import EFL13.K8Fourth.P132_50331648G04
public import EFL13.K8Fourth.P132_50331648G05
public import EFL13.K8Fourth.P132_50331648G06
@[expose] public section
namespace EFLK8Fourth.P132_50331648
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
theorem coversThird (t : Nat) (h : t ∈ EFLK8Third.T132_50331648.children) : Complete 132 50331648 t := by
  simp only [EFLK8Third.T132_50331648.children,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact N258.complete
  · exact N264.complete
  · exact N528.complete
  · exact N576.complete
  · exact N8720.complete
  · exact N8768.complete
  · exact N17408.complete
  · exact N17440.complete
  · exact N20480.complete
  · exact N20496.complete
  · exact N297024.complete
  · exact N299040.complete
  · exact N4194305.complete
  · exact N4194336.complete
  · exact N4194562.complete
  · exact N4194592.complete
  · exact N4196416.complete
  · exact N4204608.complete
  · exact N4263936.complete
  · exact N75497472.complete
  · exact N75497473.complete
  · exact N75497730.complete
end EFLK8Fourth.P132_50331648
