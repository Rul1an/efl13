module
public import EFL13.K8Third.T1_132
public import EFL13.K8Fourth.P1_132G00
public import EFL13.K8Fourth.P1_132G01
public import EFL13.K8Fourth.P1_132G02
public import EFL13.K8Fourth.P1_132G03
public import EFL13.K8Fourth.P1_132G04
public import EFL13.K8Fourth.P1_132G05
public import EFL13.K8Fourth.P1_132G06
public import EFL13.K8Fourth.P1_132G07
public import EFL13.K8Fourth.P1_132G08
@[expose] public section
namespace EFLK8Fourth.P1_132
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
theorem coversThird (t : Nat) (h : t ∈ EFLK8Third.T1_132.children) : Complete 1 132 t := by
  simp only [EFLK8Third.T1_132.children,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact N258.complete
  · exact N264.complete
  · exact N528.complete
  · exact N8200.complete
  · exact N8720.complete
  · exact N16400.complete
  · exact N16640.complete
  · exact N16656.complete
  · exact N17408.complete
  · exact N17440.complete
  · exact N294912.complete
  · exact N294944.complete
  · exact N297024.complete
  · exact N4194306.complete
  · exact N4194336.complete
  · exact N4194562.complete
  · exact N4194592.complete
  · exact N4196416.complete
  · exact N4202496.complete
  · exact N4202528.complete
  · exact N4204608.complete
  · exact N4259840.complete
  · exact N4259904.complete
  · exact N4260096.complete
  · exact N4260160.complete
  · exact N4263936.complete
  · exact N5373952.complete
  · exact N50331648.complete
  · exact N50331650.complete
  · exact N50331906.complete
  · exact N50339840.complete
end EFLK8Fourth.P1_132
