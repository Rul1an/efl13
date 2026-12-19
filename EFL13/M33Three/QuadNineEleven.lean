module
public import EFL13.M33Three.QuadNineMix
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
open EFL13Geometry (Family Linear count)
set_option maxHeartbeats 4200000
variable {F : Family} {L : Line}

def MixFit (a b c d : ℕ) := light a b c d ∧ 3 ≤ a ∧ (4 ≤ a ∨ 3 ≤ c ∨ d = 0)
def Order4.form (T : Order4 F L) :=
  ((T.R 0).card, (T.R 1).card, (T.R 2).card, (T.R 3).card)

theorem Order4.byCounts (T : Order4 F L) (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (ok : MixFit (T.R 0).card (T.R 1).card (T.R 2).card (T.R 3).card) : Colorable F := by
  obtain ⟨le,lo,safe⟩ := ok
  have cap := S.vacant _ (T.anchor 0).property
  rw [← T.size S] at cap
  apply T.mix S dis _ (by omega)
  · omega
  · have eq : load6 F L =
        quota (T.R 0).card + quota (T.R 1).card + quota (T.R 2).card + quota (T.R 3).card :=
      T.tally4 S quota
    unfold LightRows
    rw [eq]
    rcases le with left|⟨empty,h⟩
    · exact Or.inl left
    exact Or.inr ⟨⟨_,(T.anchor 3).property,(T.size S 3).symm.trans empty⟩,h⟩

theorem shape11 (a b c d : ℕ) (u : a ≤ 4) (v : b ≤ a) (w : c ≤ b) (x : d ≤ c)
    (y : 11 ≤ a+b+c+d) : MixFit a b c d ∨ (a,b,c,d) = (4,4,2,1) := by
  simp only [MixFit,light,quota,Prod.mk.injEq]
  omega

theorem Quad.eleven (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (many : 11 ≤ (Anc F L).card) :
    Colorable F ∨ ((Anc F L).card = 11 ∧ ∃ T : Order4 F L, T.form = (4,4,2,1)) := by
  obtain ⟨T⟩ := S.order
  have hi : (T.R 0).card ≤ 4 := by
    rw [T.size S]
    exact (S.row _ (T.anchor 0).property).1
  have dec (i j : Fin 4) (le : i ≤ j) : (T.R j).card ≤ (T.R i).card := by
    rw [T.size S,T.size S]
    exact T.sorted le
  rw [T.mass S] at many
  rcases shape11 _ _ _ _ hi (dec 0 1 (by decide)) (dec 1 2 (by decide))
      (dec 2 3 (by decide)) many with fit|ex
  · exact Or.inl (T.byCounts S dis fit)
  right
  refine ⟨?_,T,ex⟩
  rw [T.mass S]
  simp only [Prod.mk.injEq] at ex
  omega
end EFL13M33Three.QuadNine
