module
public import EFL13.M33Three.QuadNineNinePull
public import EFL13.M33Three.QuadNineCliqueEnd
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family Linear count)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Family} {L : Line}
namespace NineRows
theorem types (a b c d : ℕ) (u : a ≤ 4) (v : b ≤ a) (w : c ≤ b) (x : d ≤ c)
    (y : a+b+c+d = 9) :
    MixFit a b c d ∨ (a,b,c,d) = (4,3,1,1) ∨ (a,b,c,d) = (4,4,1,0) ∨
    (a,b,c,d) = (4,2,2,1) ∨ (a,b,c,d) = (3,3,2,1) ∨ (a,b,c,d) = (3,2,2,2) := by
  simp only [MixFit,light,quota,Prod.mk.injEq]
  omega

def Handles (v : ℕ × ℕ × ℕ × ℕ) :=
  ∀ {Q : Family} {K : Line} (T : Order4 Q K), Quad Q K →
    (∀ M ∈ outer Q K, ∀ N ∈ outer Q K, M ≠ N → Disjoint M N) → T.form = v → Colorable Q

theorem residual (S : Quad F L) (fail : ¬Colorable F)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (many : 9 ≤ (Anc F L).card) (T : Order4 F L) :
    (Anc F L).card = 9 ∧ (T.form = (4,4,1,0) ∨ T.form = (4,2,2,1) ∨
      T.form = (3,3,2,1) ∨ T.form = (3,2,2,2)) := by
  have high : ¬ 10 ≤ (Anc F L).card := fun h => fail (S.tenSeparated dis h)
  have mass : (Anc F L).card = 9 := by omega
  refine ⟨mass,?_⟩
  have hi : (T.R 0).card ≤ 4 := by
    rw [T.size S]
    exact (S.row _ (T.anchor 0).property).1
  have dec (i j : Fin 4) (le : i ≤ j) : (T.R j).card ≤ (T.R i).card := by
    rw [T.size S,T.size S]
    exact T.sorted le
  rw [T.mass S] at mass
  rcases types _ _ _ _ hi (dec 0 1 (by decide)) (dec 1 2 (by decide))
      (dec 2 3 (by decide)) mass with fit|ex|rest
  · exact (fail (T.byCounts S dis fit)).elim
  · simp only [Prod.mk.injEq] at ex
    exact (fail (T.singles S twinRoots dis (by omega) (by omega) (by omega) (by omega))).elim
  exact rest

theorem ofGrid {a b c d : ℕ} (ok : (a = 4 ∨ a = 3) ∧ (b = 3 ∨ b = 2))
    (cover : GridCase a b c d) : Handles (a,b,c,d) :=
  fun T S dis form => atGrid T S dis form ok cover
end NineRows
end EFL13M33Three.QuadNine
