module
public import EFL13.M33Three.QuadNineCliqueInk0
public import EFL13.M33Three.QuadNineCliqueInk1
public import EFL13.M33Three.QuadNineCliqueInk2
public import EFL13.M33Three.QuadNineCliqueInk3
public import EFL13.M33Three.QuadNineCliqueInk4
@[expose] public section
namespace EFL13M33Three.QuadNine.Clique
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family)
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
theorem atlas : ∀ t ∈ duo8, Covered t := by
  intro t m
  simp only [duo8,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact ink0
  · exact ink1
  · exact ink2
  · exact ink3
  exact ink4

theorem done4410 {F : Family} {L : Line} (T : Order4 F L) (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (form : T.form = (4,4,1,0)) : Colorable F := form4410 atlas T S dis form

end EFL13M33Three.QuadNine.Clique
