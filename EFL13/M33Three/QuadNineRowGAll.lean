module
public import EFL13.M33Three.QuadNineRowSample
public import EFL13.M33Three.QuadNineRowG4310
public import EFL13.M33Three.QuadNineRowG4220X0
public import EFL13.M33Three.QuadNineRowG4220X1
public import EFL13.M33Three.QuadNineRowG4220X2
public import EFL13.M33Three.QuadNineRowG4220X3
public import EFL13.M33Three.QuadNineRowG4220X4
public import EFL13.M33Three.QuadNineRowG4211X0
public import EFL13.M33Three.QuadNineRowG4211X1
public import EFL13.M33Three.QuadNineRowG4211X2
public import EFL13.M33Three.QuadNineRowG4211X3
public import EFL13.M33Three.QuadNineRowG4211X4
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows.Bits
set_option maxHeartbeats 48000000
set_option maxRecDepth 8192
theorem grid4310 : Grid duo7 1 0 := by
  apply grid
  intro t m
  simp only [duo7,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact solveG4310X0
  · exact solveG4310X1
  · exact solveG4310X2
  · exact solveG4310X3
  · exact solveG4310X4
  · exact solveG4310X5
  · exact solveG4310X6
theorem grid4220 : Grid duo6 2 0 := by
  apply grid
  intro t m
  simp only [duo6,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact solveG4220X0
  · exact solveG4220X1
  · exact solveG4220X2
  · exact solveG4220X3
  · exact solveG4220X4
theorem grid4211 : Grid duo6 1 1 := by
  apply grid
  intro t m
  simp only [duo6,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact solveG4211X0
  · exact solveG4211X1
  · exact solveG4211X2
  · exact solveG4211X3
  · exact solveG4211X4

open LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family)
theorem fullEight {F : Family} {L : Line} (T : Order4 F L) (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (eight : (Anc F L).card = 8) (four : (T.R 0).card = 4) : Colorable F :=
  T.eightGrids S dis eight four grid5 grid4310 grid4220 grid4211
end EFL13M33Three.QuadNine.NineRows.Bits
