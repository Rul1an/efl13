module
public import EFL13.M33Three.QuadNineRowListA
public import EFL13.M33Three.QuadNineRowSpecial0
public import EFL13.M33Three.QuadNineRowSpecial3
public import EFL13.M33Three.QuadNineRowSpecial19
public import EFL13.M33Three.QuadNineRowInkA0
public import EFL13.M33Three.QuadNineRowInkA1
public import EFL13.M33Three.QuadNineRowInkA2
public import EFL13.M33Three.QuadNineRowInkA3
public import EFL13.M33Three.QuadNineRowInkA4
public import EFL13.M33Three.QuadNineRowInkA5
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem allA : ∀ w ∈ listA, Solved 4 w := by
  intro w h
  simp only [listA,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact solvedA0
  · exact solvedA1
  · exact solvedA2
  · exact solvedA3
  · exact solvedA4
  · exact solvedA5
  · exact solvedA6
  · exact solvedA7
  · exact solvedA8
  · exact solvedA9
  · exact solvedA10
  · exact solvedA11
  · exact solvedA12
  · exact solvedA13
  · exact solvedA14
  · exact solvedA15
  · exact solvedA16
  · exact solvedA17
  · exact solvedA18
  · exact solvedA19
  · exact solvedA20
  · exact solvedA21
  · exact solvedA22
  · exact solvedA23
  · exact solvedA24
  · exact solvedA25
  · exact solvedA26
  · exact solvedA27
  · exact solvedA28
  · exact solvedA29
  · exact solvedA30
  · exact solvedA31
  · exact solvedA32
  · exact solvedA33
  · exact solvedA34
  · exact solvedA35
  · exact solvedA36
  · exact solvedA37
  · exact solvedA38
end EFL13M33Three.QuadNine.NineRows
