module
public import EFL13.K8Third.T132_258
public import EFL13.K8Fourth.P132_258G00
public import EFL13.K8Fourth.P132_258G01
public import EFL13.K8Fourth.P132_258G02
public import EFL13.K8Fourth.P132_258G03
public import EFL13.K8Fourth.P132_258G04
public import EFL13.K8Fourth.P132_258G05
@[expose] public section
namespace EFLK8Fourth.P132_258
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
theorem coversThird (t : Nat) (h : t ∈ EFLK8Third.T132_258.children) : Complete 132 258 t := by
  simp only [EFLK8Third.T132_258.children,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact N528.complete
  · exact N8193.complete
  · exact N8200.complete
  · exact N8720.complete
  · exact N16400.complete
  · exact N17408.complete
  · exact N17440.complete
  · exact N297024.complete
  · exact N4194305.complete
  · exact N4194336.complete
  · exact N4196416.complete
  · exact N4202497.complete
  · exact N4202528.complete
  · exact N4204608.complete
  · exact N4259904.complete
  · exact N4263936.complete
  · exact N50331648.complete
  · exact N50331649.complete
  · exact N50339841.complete
end EFLK8Fourth.P132_258
