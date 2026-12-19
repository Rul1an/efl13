module
public import EFL13.M33Three.LeafDuoPalette
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Duo
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {x y z a b e p : P} {J U V : Line}

def block (x y z a b e : P) : Family :=
  {{z,a},{x,a},{y,a},{x,b},{x,e},{y,e},{y,b}}

def distinct (x y z a b e : P) : Prop :=
  x ≠ y ∧ x ≠ z ∧ x ≠ a ∧ x ≠ b ∧ x ≠ e ∧ y ≠ z ∧ y ≠ a ∧ y ≠ b ∧ y ≠ e ∧ z ≠ a ∧ z ≠ b ∧ z ≠ e ∧ a ≠ b ∧ a ≠ e ∧ b ≠ e

def tag (x y z a b e : P) (r s t u v w k : C) (U : Line) (j : C) :=
    (U = {z,a} ∧ j = r) ∨
    (U = {x,a} ∧ j = s) ∨
    (U = {y,a} ∧ j = t) ∨
    (U = {x,b} ∧ j = u) ∨
    (U = {x,e} ∧ j = v) ∨
    (U = {y,e} ∧ j = w) ∨
    (U = {y,b} ∧ j = k)

set_option maxHeartbeats 1200000 in
theorem put (diff : distinct x y z a b e)
    (dx : degree Q x = 1) (dy : degree Q y = 1) (dz : degree Q z = 2)
    (da : degree Q a = 2) (db : degree Q b = 2) (de : degree Q e = 2)
    (ok : Paint (tri Q) c) :
    ∃ f : Line → C, Valid (tri Q ∪ block x y z a b e) f ∧ ∀ T ∈ tri Q, f T = c T := by
  have bound (p) : (used (tri Q) c p).card ≤ degree Q p := card_image_le
  obtain ⟨r,s,t,u,v,w,k,za,xa,ya,xb,xe,ye,yb,ne⟩ := palette _ _ _ _ _ _
    ((bound x).trans dx.le) ((bound y).trans dy.le) ((bound z).trans dz.le)
    ((bound a).trans da.le) ((bound b).trans db.le) ((bound e).trans de.le)
  have old : Valid (tri Q) c := by
    intro p T m V n h
    obtain ⟨i,j⟩ := mem_filter.mp m
    obtain ⟨l,o⟩ := mem_filter.mp n
    exact by_contra fun neq => ok T i V l neq ⟨p,mem_inter.mpr ⟨j,o⟩⟩ h
  unfold distinct at diff
  refine Five.attach old ?_ (tag x y z a b e r s t u v w k) ?_ ?_ ?_
  · apply disjoint_left.mpr
    intro T ht h
    have card (p q : P) : ({p,q} : Line).card ≠ 3 := by
      have := card_insert_le p ({q} : Line)
      rw [card_singleton] at this
      omega
    have := (mem_filter.mp ht).2
    simp only [block,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact card _ _ this
  · intro U h
    simp only [block,mem_insert,mem_singleton] at h
    unfold tag
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨r,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨s,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · exact ⟨t,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩
    · exact ⟨u,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))⟩
    · exact ⟨v,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))⟩
    · exact ⟨w,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))⟩
    · exact ⟨k,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,rfl⟩))))))⟩
  · intro U _ j m p hp
    simp only [mem_union,not_or] at za xa ya xb xe ye yb
    unfold tag at m
    rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp only [mem_insert,mem_singleton] at hp <;> grind
  intro U _ V _ j h i p m n
  unfold tag at h i
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases i with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩ <;>
      simp only [mem_insert,mem_singleton] at m n <;> grind

end Duo
end EFL13M33Three.Outside.Regular.Leaf
