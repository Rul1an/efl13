module
public import EFL13.K8Third.T8720_134218760
public import EFL13.K8Fourth.P8720_134218760G00
public import EFL13.K8Fourth.P8720_134218760G01
public import EFL13.K8Fourth.P8720_134218760G02
public import EFL13.K8Fourth.P8720_134218760G03
@[expose] public section
namespace EFLK8Fourth.P8720_134218760
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
theorem coversThird (t : Nat) (h : t ∈ EFLK8Third.T8720_134218760.children) : Complete 8720 134218760 t := by
  simp only [EFLK8Third.T8720_134218760.children,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact N16672.complete
  · exact N18436.complete
  · exact N18496.complete
  · exact N65856.complete
  · exact N294913.complete
  · exact N294944.complete
  · exact N297024.complete
  · exact N327681.complete
  · exact N327744.complete
  · exact N331776.complete
  · exact N1179649.complete
  · exact N4194464.complete
  · exact N4196416.complete
  · exact N4259841.complete
  · exact N4259904.complete
  · exact N4260160.complete
  · exact N5373953.complete
  · exact N8388800.complete
  · exact N8392706.complete
  · exact N8421696.complete
  · exact N8425476.complete
end EFLK8Fourth.P8720_134218760
