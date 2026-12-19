module
public import EFL13.M33Three.LeafPadZero
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pad
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {p q : P} {D : Finset C} {J : Finset (C ⊕ C)}

variable {S : Family}
theorem double (g : Dense Q S) (two : d S p = 2) :
    ∃ x y, x ≠ y ∧ d S x = 4 ∧ d S y = 4 ∧
      (∃ T ∈ S, p ∈ T ∧ x ∈ T) ∧ (∃ T ∈ S, p ∈ T ∧ y ∈ T) := by
  obtain ⟨U,V,ne,e⟩ := card_eq_two.mp (show (atPt S p).card = 2 from two)
  have m : U ∈ atPt S p := by simp [e]
  have n : V ∈ atPt S p := by simp [e]
  obtain ⟨u,pu⟩ := mem_filter.mp m
  obtain ⟨v,pv⟩ := mem_filter.mp n
  obtain ⟨_,x,hx,xp,h4⟩ := g.lowLink u pu two.le
  obtain ⟨_,y,hy,_,y4⟩ := g.lowLink v pv two.le
  refine ⟨x,y,?_,h4,y4,⟨U,u,pu,hx⟩,⟨V,v,pv,hy⟩⟩
  rintro rfl
  exact ne (Five.same g.lin (mem_filter.mp (g.sub u)).1 (mem_filter.mp (g.sub v)).1 xp hx pu hy pv)

def twos (S : Family) := univ.filter fun p => d S p = 2

theorem upper (g : Dense Q S) (full : ∀ x, degree Q x = 4 → x = p ∨ x = q)
    (dp : d S p = 4) : (twos S).card ≤ 4 := by
  have pick (x) (hx : x ∈ twos S) : ∃ T ∈ atPt S p, x ∈ T := by
    obtain ⟨a,b,ab,da,db,⟨T,ht,xt,at0⟩,⟨V,hv,xv,bv⟩⟩ := double g (mem_filter.mp hx).2
    rcases full a (g.four da) with rfl|e
    · exact ⟨T,mem_filter.mpr ⟨ht,at0⟩,xt⟩
    have e' := (full b (g.four db)).resolve_right (by grind)
    exact ⟨V,mem_filter.mpr ⟨hv,by rw [← e']; exact bv⟩,xv⟩
  choose! f hit val using pick
  have inj : Set.InjOn f (twos S) := by
    intro x hx y hy eq
    obtain ⟨m,pt⟩ := mem_filter.mp (hit x hx)
    obtain ⟨a,ha,b,hb,ap,bp,ab,n⟩ := g.bound m pt
    have dx := (mem_filter.mp hx).2
    have dy := (mem_filter.mp hy).2
    have xt := val x hx
    have yt := val y hy
    rw [← eq] at yt
    have sel (z) (hz : z ∈ f x) (dz : d S z = 2) : z = a ∨ z = b := by
      have ne : z ≠ p := by grind
      have du := (mem_filter.mp (g.sub m)).2
      have eq : (f x).erase p = {a,b} := by
        apply Eq.symm
        apply eq_of_subset_of_card_le
        · exact insert_subset (mem_erase.mpr ⟨ap,ha⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨bp,hb⟩))
        rw [card_erase_of_mem pt,du,card_insert_of_notMem (by simp [ab]),card_singleton]
      have h := mem_erase.mpr ⟨ne,hz⟩
      simpa [eq] using h
    have := sel x xt dx
    have := sel y yt dy
    grind
  have h := card_le_card_of_injOn f hit inj
  exact h.trans dp.le

end Pad
end EFL13M33Three.Outside.Regular.Leaf
