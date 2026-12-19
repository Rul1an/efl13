module
public import EFL13.M33Three.QuadNineTwin3311
public import EFL13.M33Three.QuadNineSix3311
public import EFL13.M33Three.QuadNineNineRest
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows
open Finset LL EFL13Completion
open EFL13Geometry (Family)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem done3311 : Handles (3,3,1,1) := by
  intro F L T S dis form
  by_cases small : (hidden F L).card ≤ 2
  · exact T.twin3311 S dis form small
  have cap := S.vacant _ (T.anchor 0).property
  rw [← T.size S] at cap
  apply T.six3311 S dis form
  simp only [Order4.form,Prod.mk.injEq] at form
  omega

theorem done3320 : Handles (3,3,2,0) := by
  intro F L T S dis form
  apply T.byCounts S dis
  simp only [Order4.form,Prod.mk.injEq] at form
  simp only [MixFit,light,quota]
  omega

theorem eightTypes (a b c d : ℕ) (u : a ≤ 4) (v : b ≤ a) (w : c ≤ b) (x : d ≤ c)
    (y : a+b+c+d = 8) :
    (a,b,c,d) = (4,4,0,0) ∨ (a,b,c,d) = (4,3,1,0) ∨ (a,b,c,d) = (4,2,2,0) ∨
    (a,b,c,d) = (4,2,1,1) ∨ (a,b,c,d) = (3,3,2,0) ∨ (a,b,c,d) = (3,3,1,1) ∨
    (a,b,c,d) = (3,2,2,1) ∨ (a,b,c,d) = (2,2,2,2) := by
  have ha : a = 2 ∨ a = 3 ∨ a = 4 := by omega
  have hb : b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    simp [Prod.mk.injEq] <;> omega

end EFL13M33Three.QuadNine.NineRows
