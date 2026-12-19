module
public import EFL13.M33Three.LeafDuoForms
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Duo
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {x y z a b e p : P} {J U V : Line}

variable {d u : P}

theorem isolatedBound (lin : Linear Q) (cov : Covers Q) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (pos : 0 < degree Q p) (none : Isolated Q L p) :
    L.card ≤ 2 * degree Q p + 1 := by
  have sub : L ⊆ support Q p := by
    intro i hi
    by_cases pi : p = i
    · obtain ⟨U,hu⟩ := card_pos.mp (show 0 < (atPt (tri Q) p).card from pos)
      exact mem_biUnion.mpr ⟨U,hu,pi ▸ (mem_filter.mp hu).2⟩
    obtain ⟨U,m,k⟩ := Five.missing lin cov cap pi (none i hi)
    exact mem_biUnion.mpr ⟨U,m,k⟩
  exact (card_le_card sub).trans_eq (support_size lin p pos)

theorem forced (lin : Linear Q) (cov : Covers Q) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (dx : degree Q x = 1) (da : degree Q a = 2) (db : degree Q b = 2)
    (ab : a ≠ b) (na : ¬ link Q x a) (nb : ¬ link Q x b) : {x,a,b} ∈ tri Q := by
  have xa : x ≠ a := by rintro rfl; omega
  have xb : x ≠ b := by rintro rfl; omega
  obtain ⟨U,m,h⟩ := Five.missing lin cov cap xa na
  obtain ⟨V,n,k⟩ := Five.missing lin cov cap xb nb
  have eq := card_le_one.mp (show (atPt (tri Q) x).card ≤ 1 from dx.le) U m V n
  subst V
  obtain ⟨t,hx⟩ := mem_filter.mp m
  have e : ({x,a,b} : Line) = U := by
    apply eq_of_subset_of_card_le (insert_subset hx (insert_subset h (singleton_subset_iff.mpr k)))
    rw [(mem_filter.mp t).2]; simp [xa,xb,ab]
  exact e.symm ▸ t

theorem noPair (lin : Linear Q) (cov : Covers Q) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (dx : degree Q x = 1) (da : degree Q a = 2) (db : degree Q b = 2)
    (ab : a ≠ b) (na : ¬ link Q x a) (nb : ¬ link Q x b) (m : link Q a b) : False := by
  have t := forced lin cov cap dx da db ab na nb
  have eq := Five.same lin (mem_filter.mp m).1 (mem_filter.mp t).1 ab
    (by simp) (by simp) (by simp) (by simp)
  have := (mem_filter.mp t).2
  rw [← eq,(mem_filter.mp m).2] at this
  omega

theorem noTwin (lin : Linear Q) (cov : Covers Q) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (dx : degree Q x = 1) (dy : degree Q y = 1) (da : degree Q a = 2) (db : degree Q b = 2)
    (xy : x ≠ y) (ab : a ≠ b)
    (xa : ¬ link Q x a) (xb : ¬ link Q x b) (ya : ¬ link Q y a) (yb : ¬ link Q y b) : False := by
  have l := forced lin cov cap dx da db ab xa xb
  have r := forced lin cov cap dy da db ab ya yb
  have eq := Five.same lin (mem_filter.mp l).1 (mem_filter.mp r).1 ab
    (by simp) (by simp) (by simp) (by simp)
  have m : x ∈ ({y,a,b} : Line) := by rw [← eq]; simp
  simp only [mem_insert,mem_singleton] at m
  grind

end Duo
end EFL13M33Three.Outside.Regular.Leaf
