module
public import EFL13.K8Third.T1_294912
public import EFL13.K8Fourth.P1_294912G00
public import EFL13.K8Fourth.P1_294912G01
public import EFL13.K8Fourth.P1_294912G02
public import EFL13.K8Fourth.P1_294912G03
public import EFL13.K8Fourth.P1_294912G04
public import EFL13.K8Fourth.P1_294912G05
public import EFL13.K8Fourth.P1_294912G06
public import EFL13.K8Fourth.P1_294912G07
public import EFL13.K8Fourth.P1_294912G08
public import EFL13.K8Fourth.P1_294912G09
public import EFL13.K8Fourth.P1_294912G10
@[expose] public section
namespace EFLK8Fourth.P1_294912
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
theorem coversThird (t : Nat) (h : t ∈ EFLK8Third.T1_294912.children) : Complete 1 294912 t := by
  simp only [EFLK8Third.T1_294912.children,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact N132.complete
  · exact N144.complete
  · exact N160.complete
  · exact N2112.complete
  · exact N8200.complete
  · exact N8224.complete
  · exact N8720.complete
  · exact N8736.complete
  · exact N10304.complete
  · exact N65540.complete
  · exact N65552.complete
  · exact N65600.complete
  · exact N65800.complete
  · exact N65808.complete
  · exact N65856.complete
  · exact N66624.complete
  · exact N540672.complete
  · exact N540704.complete
  · exact N542784.complete
  · exact N589824.complete
  · exact N589832.complete
  · exact N589888.complete
  · exact N590400.complete
  · exact N1179648.complete
  · exact N1179656.complete
  · exact N1180176.complete
  · exact N5373952.complete
  · exact N10485760.complete
  · exact N10485762.complete
  · exact N10485904.complete
  · exact N134217730.complete
  · exact N134217860.complete
  · exact N134217872.complete
  · exact N134225920.complete
  · exact N134225928.complete
  · exact N134226448.complete
  · exact N134758400.complete
end EFLK8Fourth.P1_294912
