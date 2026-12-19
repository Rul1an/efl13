module
public import EFL13.K8Third.T8720_17412
public import EFL13.K8Fourth.P8720_17412G00
public import EFL13.K8Fourth.P8720_17412G01
public import EFL13.K8Fourth.P8720_17412G02
public import EFL13.K8Fourth.P8720_17412G03
public import EFL13.K8Fourth.P8720_17412G04
@[expose] public section
namespace EFLK8Fourth.P8720_17412
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
theorem coversThird (t : Nat) (h : t ∈ EFLK8Third.T8720_17412.children) : Complete 8720 17412 t := by
  simp only [EFLK8Third.T8720_17412.children,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact N33032.complete
  · exact N33056.complete
  · exact N34880.complete
  · exact N262304.complete
  · exact N264194.complete
  · exact N264256.complete
  · exact N294913.complete
  · exact N294944.complete
  · exact N296960.complete
  · exact N297024.complete
  · exact N327681.complete
  · exact N327744.complete
  · exact N331776.complete
  · exact N1048768.complete
  · exact N1052674.complete
  · exact N1052680.complete
  · exact N1081408.complete
  · exact N1085448.complete
  · exact N1179649.complete
  · exact N1179656.complete
  · exact N5243072.complete
  · exact N5246978.complete
  · exact N5373953.complete
  · exact N134217864.complete
  · exact N134217992.complete
  · exact N134250760.complete
  · exact N134479873.complete
  · exact N134479874.complete
  · exact N134480000.complete
  · exact N134512641.complete
end EFLK8Fourth.P8720_17412
