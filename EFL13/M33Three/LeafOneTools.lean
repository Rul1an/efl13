module
public import EFL13.M33Three.LeafOneHelpers
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace One
open EFLF3 EFL13M33Three.Outside.ShortPure Five Duo Sharp
variable {x y z a b e p u v w : P} {J U V : Line}

variable {i j : P}

theorem closes (lin : Linear Q) (cov : Covers Q) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (dx : degree Q x = 1) (xa : x ≠ a) (xb : x ≠ b) (ab : a ≠ b)
    (na : ¬ link Q x a) (nb : ¬ link Q x b) (yes : link Q a b) : False := by
  obtain ⟨U,m,h⟩ := Five.missing lin cov cap xa na
  obtain ⟨V,n,k⟩ := Five.missing lin cov cap xb nb
  have eq := card_le_one.mp (show (atPt (tri Q) x).card ≤ 1 from dx.le) U m V n
  subst V
  have ht := (mem_filter.mp (mem_filter.mp m).1)
  have f := Five.same lin (mem_filter.mp yes).1 ht.1 ab (by simp) (by simp) h k
  have g := ht.2
  rw [← f,(mem_filter.mp yes).2] at g
  omega

theorem bump {n : ℕ} (h : d H p ≤ n) (i j : P) :
    d (insert {i,j} H) p ≤ n+1 :=
  (Duo.up H i j p).trans (Nat.add_le_add h (by split <;> omega))

theorem stay {n : ℕ} (h : d H p ≤ n) (i j : P) (pi : p ≠ i) (pj : p ≠ j) :
    d (insert {i,j} H) p ≤ n := by
  have k := Duo.up H i j p
  rw [ite_eq_right (not_or.mpr ⟨pi,pj⟩),Nat.add_zero] at k
  exact k.trans h

theorem build {n k : ℕ} (h : Can H) (i j : P) (hi : d H i ≤ n)
    (hj : d H j ≤ k) (s : n + k ≤ 5) : Can (insert {i,j} H) :=
  grow h ((Nat.add_le_add hi hj).trans s)

theorem initial {n : ℕ} (h : degree Q p = n) : d (tri Q) p ≤ n := h.le

end One
end EFL13M33Three.Outside.Regular.Leaf
