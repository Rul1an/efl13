module
public import EFL13.K8Third.T132_4263936
public import EFL13.K8Fourth.P132_4263936G00
public import EFL13.K8Fourth.P132_4263936G01
public import EFL13.K8Fourth.P132_4263936G02
public import EFL13.K8Fourth.P132_4263936G03
public import EFL13.K8Fourth.P132_4263936G04
public import EFL13.K8Fourth.P132_4263936G05
public import EFL13.K8Fourth.P132_4263936G06
public import EFL13.K8Fourth.P132_4263936G07
@[expose] public section
namespace EFLK8Fourth.P132_4263936
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
theorem coversThird (t : Nat) (h : t ∈ EFLK8Third.T132_4263936.children) : Complete 132 4263936 t := by
  simp only [EFLK8Third.T132_4263936.children,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact N8720.complete
  · exact N8736.complete
  · exact N8768.complete
  · exact N10248.complete
  · exact N10304.complete
  · exact N17440.complete
  · exact N18448.complete
  · exact N18496.complete
  · exact N133128.complete
  · exact N263200.complete
  · exact N263232.complete
  · exact N264208.complete
  · exact N264256.complete
  · exact N297024.complete
  · exact N395280.complete
  · exact N1049152.complete
  · exact N1066048.complete
  · exact N8388866.complete
  · exact N8388880.complete
  · exact N8388928.complete
  · exact N8389634.complete
  · exact N8389696.complete
  · exact N8396816.complete
  · exact N8396864.complete
  · exact N8397888.complete
  · exact N8421377.complete
  · exact N8421440.complete
  · exact N8421696.complete
  · exact N8519681.complete
  · exact N8519696.complete
  · exact N8519952.complete
  · exact N8520704.complete
  · exact N8912960.complete
  · exact N50331649.complete
  · exact N50331906.complete
  · exact N134217986.complete
  · exact N134217992.complete
  · exact N134218242.complete
  · exact N134218256.complete
  · exact N134226448.complete
  · exact N134235136.complete
  · exact N134479888.complete
end EFLK8Fourth.P132_4263936
