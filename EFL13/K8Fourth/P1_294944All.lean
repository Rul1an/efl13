module
public import EFL13.K8Third.T1_294944
public import EFL13.K8Fourth.P1_294944G00
public import EFL13.K8Fourth.P1_294944G01
public import EFL13.K8Fourth.P1_294944G02
public import EFL13.K8Fourth.P1_294944G03
public import EFL13.K8Fourth.P1_294944G04
public import EFL13.K8Fourth.P1_294944G05
public import EFL13.K8Fourth.P1_294944G06
public import EFL13.K8Fourth.P1_294944G07
public import EFL13.K8Fourth.P1_294944G08
public import EFL13.K8Fourth.P1_294944G09
@[expose] public section
namespace EFLK8Fourth.P1_294944
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
theorem coversThird (t : Nat) (h : t ∈ EFLK8Third.T1_294944.children) : Complete 1 294944 t := by
  simp only [EFLK8Third.T1_294944.children,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact N8720.complete
  · exact N8768.complete
  · exact N10248.complete
  · exact N10304.complete
  · exact N12296.complete
  · exact N65800.complete
  · exact N65808.complete
  · exact N65856.complete
  · exact N66564.complete
  · exact N66624.complete
  · exact N69636.complete
  · exact N69648.complete
  · exact N131336.complete
  · exact N131344.complete
  · exact N132100.complete
  · exact N133124.complete
  · exact N133136.complete
  · exact N540736.complete
  · exact N542720.complete
  · exact N542784.complete
  · exact N544768.complete
  · exact N589832.complete
  · exact N589888.complete
  · exact N590336.complete
  · exact N590400.complete
  · exact N593920.complete
  · exact N593928.complete
  · exact N655368.complete
  · exact N655872.complete
  · exact N657408.complete
  · exact N657416.complete
  · exact N1179656.complete
  · exact N1179664.complete
  · exact N1180160.complete
  · exact N1180176.complete
  · exact N1180672.complete
  · exact N1180680.complete
  · exact N5373952.complete
  · exact N10485762.complete
  · exact N10485888.complete
  · exact N10485904.complete
  · exact N134217860.complete
  · exact N134217872.complete
  · exact N134225928.complete
  · exact N134226432.complete
  · exact N134226448.complete
  · exact N134758400.complete
end EFLK8Fourth.P1_294944
