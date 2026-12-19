module
public import EFL13.K8Third.T1_5373952
public import EFL13.K8Fourth.P1_5373952G00
public import EFL13.K8Fourth.P1_5373952G01
@[expose] public section
namespace EFLK8Fourth.P1_5373952
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
theorem coversThird (t : Nat) (h : t ∈ EFLK8Third.T1_5373952.children) : Complete 1 5373952 t := by
  simp only [EFLK8Third.T1_5373952.children,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact N8720.complete
  · exact N8736.complete
  · exact N10304.complete
  · exact N294944.complete
  · exact N297024.complete
  · exact N2162696.complete
  · exact N2163216.complete
  · exact N10518528.complete
end EFLK8Fourth.P1_5373952
