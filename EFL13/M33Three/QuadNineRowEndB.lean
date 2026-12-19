module
public import EFL13.M33Three.QuadNineRowAllB
public import EFL13.M33Three.QuadNineRowStepB0
public import EFL13.M33Three.QuadNineRowStepB1
public import EFL13.M33Three.QuadNineRowStepB2
public import EFL13.M33Three.QuadNineRowStepB3
public import EFL13.M33Three.QuadNineRowStepB4
public import EFL13.M33Three.QuadNineRowStepB5
public import EFL13.M33Three.QuadNineRowStepB6
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem needB : Need 2 := by
  apply finishSections
  intro t h
  simp only [ShortBase.ends,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact goB0 allB
  · exact goB1 allB
  · exact goB2 allB
  · exact goB3 allB
  · exact goB4 allB
  · exact goB5 allB
  · exact goB6 allB
end EFL13M33Three.QuadNine.NineRows
