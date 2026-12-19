module
public import EFL13.K8Third.T132_50331649
public import EFL13.K8Fourth.P132_50331649G00
public import EFL13.K8Fourth.P132_50331649G01
public import EFL13.K8Fourth.P132_50331649G02
public import EFL13.K8Fourth.P132_50331649G03
public import EFL13.K8Fourth.P132_50331649G04
@[expose] public section
namespace EFLK8Fourth.P132_50331649
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
theorem coversThird (t : Nat) (h : t ∈ EFLK8Third.T132_50331649.children) : Complete 132 50331649 t := by
  simp only [EFLK8Third.T132_50331649.children,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact N8720.complete
  · exact N8768.complete
  · exact N16656.complete
  · exact N16704.complete
  · exact N17440.complete
  · exact N17472.complete
  · exact N20496.complete
  · exact N294944.complete
  · exact N294976.complete
  · exact N297024.complete
  · exact N299040.complete
  · exact N393232.complete
  · exact N394272.complete
  · exact N4194562.complete
  · exact N4194592.complete
  · exact N4196416.complete
  · exact N4202528.complete
  · exact N4204608.complete
  · exact N4259904.complete
  · exact N4260096.complete
  · exact N4260160.complete
  · exact N4263936.complete
  · exact N5373952.complete
  · exact N75497474.complete
  · exact N75497730.complete
  · exact N75505664.complete
end EFLK8Fourth.P132_50331649
