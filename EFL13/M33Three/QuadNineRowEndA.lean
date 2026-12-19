module
public import EFL13.M33Three.QuadNineRowAllA
public import EFL13.M33Three.QuadNineRowStepA0
public import EFL13.M33Three.QuadNineRowStepA1
public import EFL13.M33Three.QuadNineRowStepA2
public import EFL13.M33Three.QuadNineRowStepA3
public import EFL13.M33Three.QuadNineRowStepA4
public import EFL13.M33Three.QuadNineRowStepA5
public import EFL13.M33Three.QuadNineRowStepA6
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem needA : Need 1 := by
  apply finishSections
  intro t h
  simp only [ShortBase.ends,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact goA0 allA
  · exact goA1 allA
  · exact goA2 allA
  · exact goA3 allA
  · exact goA4 allA
  · exact goA5 allA
  · exact goA6 allA
end EFL13M33Three.QuadNine.NineRows
