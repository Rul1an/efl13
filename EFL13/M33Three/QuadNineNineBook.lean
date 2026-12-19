module
public import EFL13.M33Three.QuadNineNineWitness0
public import EFL13.M33Three.QuadNineNineWitness1
public import EFL13.M33Three.QuadNineNineWitness2
public import EFL13.M33Three.QuadNineNineWitness3
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows
open Finset LL Clique EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family)
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
def book : List Four := cases0 ++ cases1 ++ cases2 ++ cases3
theorem bookSize : book.length = 55 := by decide +kernel
theorem found {q : Four} (h : q ∈ book) : Direct q := by
  simp only [book,List.mem_append] at h
  exact h.elim (fun v => v.elim (fun w => w.elim (direct0 q) (direct1 q)) (direct2 q)) (direct3 q)
end EFL13M33Three.QuadNine.NineRows
