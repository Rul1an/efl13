module
public import EFL13.M33Three.QuadNineStage
@[expose] public section

namespace EFL13M33Three.QuadNine.NineRows.Stage
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family)

theorem viaFour {F : Family} {L : Line} {a b c d : ℕ} {u v w z : List Four}
    (T : Order4 F L) (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (form : T.form = (a,b,c,d))
    (h0 : StageParent 0 a ([],[],[],[]) u)
    (h1 : ∀ q ∈ u, StageParent 1 b q v)
    (h2 : ∀ q ∈ v, StageParent 2 c q w)
    (h3 : ∀ q ∈ w, StageParent 3 d q z)
    (colors : ∀ q ∈ z, Direct q) : Colorable F := by
  simp only [Order4.form,Prod.mk.injEq] at form
  obtain ⟨sa,sb,sc,sd⟩ := form
  have t1 : Stage T 1 u := (start T S).step S (by decide) sa (by
    intro q m
    rw [List.mem_singleton.mp m]
    exact h0)
  have t2 : Stage T 2 v := t1.step S (by decide) sb h1
  have t3 : Stage T 3 w := t2.step S (by decide) sc h2
  have t4 : Stage T 4 z := t3.step S (by decide) sd h3
  exact t4.finish S dis colors

end EFL13M33Three.QuadNine.NineRows.Stage
