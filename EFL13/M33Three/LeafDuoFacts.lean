module
public import EFL13.M33Three.LeafDuoObstruction
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Duo
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {x y z a b e p : P} {J U V : Line}
variable {d u v w i j : P}

theorem three (lin : Linear Q) (cov : Covers Q) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (dx : degree Q x = 1) (xa : x ≠ a) (xb : x ≠ b) (xe : x ≠ e)
    (ab : a ≠ b) (ae : a ≠ e) (be : b ≠ e)
    (p : ¬ link Q x a) (q : ¬ link Q x b) (r : ¬ link Q x e) : False := by
  have none : Isolated Q {x,a,b,e} x := by
    intro k h
    simp only [mem_insert,mem_singleton] at h
    rcases h with m|m|m|m <;> subst k
    · exact loop _
    · exact p
    · exact q
    · exact r
  have lim := isolatedBound lin cov cap (by omega) none
  simp [xa,xb,xe,ab,ae,be,dx] at lim

theorem badSix (lin : Linear Q) (cov : Covers Q) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (size : L.card = 6) (dx : degree Q x = 2) (none : Isolated Q L x) : False := by
  have lim := isolatedBound lin cov cap (by omega) none
  omega

theorem badFour (lin : Linear Q) (cov : Covers Q) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (ab : a ≠ b) (ae : a ≠ e) (ad : a ≠ d) (be : b ≠ e) (bd : b ≠ d) (ed : e ≠ d)
    (da : degree Q a = 2) (db : degree Q b = 2) (de : degree Q e = 2) (dd : degree Q d = 2)
    (p : ¬ link Q a b) (q : ¬ link Q a e) (r : ¬ link Q a d)
    (s : ¬ link Q b e) (t : ¬ link Q b d) (u : ¬ link Q e d) : False := by
  have size : ({a,b,e,d} : Line).card = 4 := by simp [ab,ae,ad,be,bd,ed]
  have low (z) (m : z ∈ ({a,b,e,d} : Line)) : degree Q z ≤ 2 := by
    simp only [mem_insert,mem_singleton] at m
    grind
  obtain ⟨i,hi,j,hj,g⟩ := quadLink lin cov cap size low
  have f := Five.flip g
  have ne : i ≠ j := by rintro rfl; exact loop _ g
  simp only [mem_insert,mem_singleton] at hi hj
  grind

theorem rev {i j : P} (no : ¬ link Q i j) : ¬ link Q j i := fun h => no (Five.flip h)

def Shape (Q : Family) (x y a b c d : P) :=
  link Q x y ∧ link Q a b ∧ link Q y a ∧ link Q x d ∧
  ((link Q y c ∧ link Q x a ∧ ¬ link Q b c ∧ ¬ link Q b d ∧ ¬ link Q x b) ∨
   (link Q y c ∧ link Q x b) ∨
   (link Q y c ∧ link Q x c ∧ ¬ link Q y b) ∨
   (link Q y b ∧ link Q x c ∧ ¬ link Q y c))

def Menu (Q : Family) (L J : Line) :=
  ∃ x y a b c d : P, L = {x,y} ∧ J = {a,b,c,d} ∧ Shape Q x y a b c d

end Duo
end EFL13M33Three.Outside.Regular.Leaf
