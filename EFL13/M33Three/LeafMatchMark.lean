module
public import EFL13.M33Three.LeafMatchArms
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace DoubleStar
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {x y z p : P} {U V W T D : Line} {B S : Family} {f : Line → Line}

def Mark (Q : Family) (T : Line) (I : Family) :=
  ∃ p ∈ T, degree Q p ≤ 3 ∧ ∀ V ∈ I, p ∈ V

theorem mark (sep : apart Q) (dx : degree Q x = 4) (m : T ∈ atPt (tri Q) x)
    (r : R.card = 3) (out : ∀ V ∈ R, x ∉ V) (all : ∀ V ∈ R, ¬ Disjoint T V) :
    ∃ I ∈ R.powersetCard 2, Mark Q T I := by
  obtain ⟨ht,xt⟩ := mem_filter.mp m
  have pick (V) (v : V ∈ R) : ∃ p, p ∈ T.erase x ∧ p ∈ V := by
    obtain ⟨p,h,g⟩ := not_disjoint_iff.mp (all V v)
    exact ⟨p,mem_erase.mpr ⟨fun e => out V v (e ▸ g),h⟩,g⟩
  choose! f a b using pick
  have n : ¬ Set.InjOn f ↑R := by
    intro inj
    have := card_le_card_of_injOn f a inj
    rw [r,card_erase_of_mem xt,(mem_filter.mp ht).2] at this
    omega
  unfold Set.InjOn at n
  push Not at n
  obtain ⟨U,u,V,v,eq,uv⟩ := n
  obtain ⟨px,pt⟩ := mem_erase.mp (a U u)
  refine ⟨{U,V},mem_powersetCard.mpr ⟨insert_subset u (singleton_subset_iff.mpr v),card_pair uv⟩,
    f U,pt,sep T ht x xt dx _ pt px,?_⟩
  intro L l
  simp only [mem_insert,mem_singleton] at l
  rcases l with h|h <;> subst L
  · exact b U u
  rw [eq]
  exact b V v

theorem only {I : Family} (lin : Linear Q) (sub : I ⊆ tri Q) (size : I.card = 2)
    (t : T ∈ tri Q) (u : U ∈ tri Q) (nt : T ∉ I) (nu : U ∉ I)
    (a : Mark Q T I) (b : Mark Q U I) : T = U := by
  obtain ⟨p,pt,d,h⟩ := a
  obtain ⟨q,qu,_,k⟩ := b
  have e : p = q := by
    by_contra ne
    obtain ⟨V,W,vw,eq⟩ := card_eq_two.mp size
    have v : V ∈ I := by simp [eq]
    have w : W ∈ I := by simp [eq]
    exact vw (Five.same lin (mem_filter.mp (sub v)).1 (mem_filter.mp (sub w)).1
      ne (h V v) (k V v) (h W w) (k W w))
  subst q
  by_contra ne
  have inc : insert T (insert U I) ⊆ atPt (tri Q) p := by
    refine insert_subset (mem_filter.mpr ⟨t,pt⟩) (insert_subset (mem_filter.mpr ⟨u,qu⟩) ?_)
    exact fun V m => mem_filter.mpr ⟨sub m,h V m⟩
  have bound := card_le_card inc
  rw [card_insert_of_notMem (by simp [ne,nt]),card_insert_of_notMem nu,size] at bound
  change 2 + 1 + 1 ≤ degree Q p at bound
  omega

end DoubleStar
end EFL13M33Three.Outside.Regular.Leaf
