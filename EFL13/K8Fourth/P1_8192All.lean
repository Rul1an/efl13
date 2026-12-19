module
public import EFL13.K8Third.T1_8192
public import EFL13.K8Fourth.P1_8192G00
public import EFL13.K8Fourth.P1_8192G01
public import EFL13.K8Fourth.P1_8192G02
public import EFL13.K8Fourth.P1_8192G03
public import EFL13.K8Fourth.P1_8192G04
@[expose] public section
namespace EFLK8Fourth.P1_8192
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
theorem coversThird (t : Nat) (h : t ∈ EFLK8Third.T1_8192.children) : Complete 1 8192 t := by
  simp only [EFLK8Third.T1_8192.children,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact N132.complete
  · exact N136.complete
  · exact N528.complete
  · exact N16388.complete
  · exact N16400.complete
  · exact N16656.complete
  · exact N17440.complete
  · exact N294912.complete
  · exact N294944.complete
  · exact N297024.complete
  · exact N4194306.complete
  · exact N4194336.complete
  · exact N4194436.complete
  · exact N4194464.complete
  · exact N4196416.complete
  · exact N4259840.complete
  · exact N4259844.complete
  · exact N4259904.complete
  · exact N4260160.complete
  · exact N5373952.complete
  · exact N50331648.complete
  · exact N50331650.complete
  · exact N50331780.complete
end EFLK8Fourth.P1_8192
