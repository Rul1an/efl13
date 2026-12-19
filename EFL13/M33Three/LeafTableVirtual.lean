module
public import EFL13.M33Three.LeafTableHalf
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}

structure FullFour (G : I4 → I4 → Prop) (F : I4 → Finset C) (f : I4 → I4 → C) : Prop where
  symm : ∀ a b, f a b = f b a
  free : ∀ a b, a ≠ b → f a b ∉ F a
  diff : ∀ a b d, a ≠ b → a ≠ d → f a b = f a d → b = d
  paleEdge : ∀ a b, a ≠ b → ¬ G a b → f a b ∈ pale
  unique : ∀ a b d e, a ≠ b → d ≠ e → ¬ G a b → ¬ G d e → f a b = f d e → a = d ∨ a = e

theorem virtual {G : I4 → I4 → Prop} {F : I4 → Finset C} {f : I4 → I4 → C}
    (h : Local G F) (size : ∀ a, 1 ≤ (F a).card) (s : FullFour G F f) :
    Works G F pale := by
  classical
  let B := fun a b => if G a b then some (f a b) else none
  let J := fun a => (univ.erase a).filter fun b => ¬ G a b
  let W := fun a => (J a).image (f a)
  have old (a b i) (e : B a b = some i) : G a b ∧ f a b = i := by
    by_cases g : G a b
    · exact ⟨g,by simpa [B,g] using e⟩
    simp [B,g] at e
  have ne (a b) (g : G a b) : a ≠ b := by rintro rfl; exact h.irr _ g
  have new (a i) (m : i ∈ W a) : ∃ b, a ≠ b ∧ ¬ G a b ∧ f a b = i := by
    obtain ⟨b,hb,e⟩ := mem_image.mp m
    obtain ⟨v,u⟩ := mem_filter.mp hb
    exact ⟨b,(mem_erase.mp v).1.symm,u,e⟩
  have full (a b) (g : G a b) : B a b ≠ none := by simp [B,g]
  refine ⟨B,W,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a b
    have e : G a b ↔ G b a := ⟨h.rev _ _,h.rev _ _⟩
    simp only [B,e,s.symm a b]
  · intro a b m
    by_contra ng
    exact m (ite_eq_right ng)
  · intro a b i m
    obtain ⟨g,rfl⟩ := old a b i m
    refine ⟨s.free a b (ne a b g),?_⟩
    intro w
    obtain ⟨d,k,n,e⟩ := new _ _ w
    exact n ((s.diff a d b k (ne a b g) e).symm ▸ g)
  · intro a b d i k u
    obtain ⟨g,rfl⟩ := old _ _ _ k
    obtain ⟨r,e⟩ := old _ _ _ u
    exact s.diff _ _ _ (ne _ _ g) (ne _ _ r) e.symm
  · intro a
    have inj : Set.InjOn (f a) ↑(J a) := by
      intro b r d t
      exact s.diff _ _ _ (mem_erase.mp (mem_filter.mp r).1).1.symm
        (mem_erase.mp (mem_filter.mp t).1).1.symm
    have w : (W a).card = (J a).card := card_image_of_injOn inj
    have sub : univ.erase a ⊆ assigned B a ∪ J a := by
      intro b m
      by_cases g : G a b
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,full a b g⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨m,g⟩)
    have le := (card_le_card sub).trans (card_union_le _ _)
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at le
    have := size a
    omega
  · exact fun a b _ m _ k _ => (full a b m k).elim
  · exact fun a b g k => (full a b g k).elim
  · intro a i w
    obtain ⟨b,k,n,rfl⟩ := new _ _ w
    exact ⟨s.paleEdge a b k n,s.free _ _ k⟩
  intro i
  let A := univ.filter fun a => i ∈ W a
  by_cases m : A.Nonempty
  · obtain ⟨a,u⟩ := m
    obtain ⟨b,k,n,e⟩ := new _ _ (mem_filter.mp u).2
    have sub : A ⊆ {a,b} := by
      intro d t
      obtain ⟨z,l,r,q⟩ := new _ _ (mem_filter.mp t).2
      simpa only [mem_insert,mem_singleton] using s.unique d z a b l k r n (q.trans e.symm)
    exact (card_le_card sub).trans (by simp [k])
  change A.card ≤ 2
  rw [not_nonempty_iff_eq_empty.mp m,card_empty]
  decide

end Table
end EFL13M33Three.Outside.Regular.Leaf
