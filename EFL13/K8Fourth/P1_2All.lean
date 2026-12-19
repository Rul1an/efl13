module
public import EFL13.K8Third.T1_2
public import EFL13.K8Fourth.P1_2G00
public import EFL13.K8Fourth.P1_2G01
public import EFL13.K8Fourth.P1_2G02
public import EFL13.K8Fourth.P1_2G03
@[expose] public section
namespace EFLK8Fourth.P1_2
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
theorem coversThird (t : Nat) (h : t ∈ EFLK8Third.T1_2.children) : Complete 1 2 t := by
  simp only [EFLK8Third.T1_2.children,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact N132.complete
  · exact N264.complete
  · exact N8200.complete
  · exact N8704.complete
  · exact N8720.complete
  · exact N262160.complete
  · exact N262272.complete
  · exact N262288.complete
  · exact N263168.complete
  · exact N263200.complete
  · exact N294912.complete
  · exact N294944.complete
  · exact N296960.complete
  · exact N297024.complete
  · exact N5242880.complete
  · exact N5242944.complete
  · exact N5243008.complete
  · exact N5243072.complete
  · exact N5246976.complete
  · exact N5373952.complete
end EFLK8Fourth.P1_2
