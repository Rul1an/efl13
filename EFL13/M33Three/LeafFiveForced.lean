module
public import EFL13.M33Three.LeafFiveLocal
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Five
variable {x y : P} {U V J : Line}

def link (Q : Family) (x y : P) := ({x,y} : Line) ∈ pairs Q

theorem flip (m : link Q x y) : link Q y x := by rwa [link,pair_comm]
theorem loop (x : P) : ¬ link Q x x := by
  intro m
  have := (mem_filter.mp m).2
  simp at this

theorem missing (lin : Linear Q) (cov : Covers Q) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (ne : x ≠ y) (m : ¬ link Q x y) :
    ∃ T ∈ atPt (tri Q) x, y ∈ T := by
  have n : ({x,y} : Line) ∉ Q := fun h => m (mem_filter.mpr ⟨h,by simp [ne]⟩)
  obtain ⟨T,h,s,t,k⟩ := not_not.mp (mt (forced_pair lin cov ne).mpr n)
  exact ⟨T,mem_filter.mpr ⟨mem_filter.mpr ⟨h,le_antisymm (cap _ h) k⟩,s⟩,t⟩

theorem same (lin : Linear Q) (a : U ∈ Q) (b : V ∈ Q) (ne : x ≠ y)
    (i : x ∈ U) (j : y ∈ U) (k : x ∈ V) (l : y ∈ V) : U = V := by
  by_contra diff
  exact disjoint_left.mp (punctured_disjoint lin x a b i k diff)
    (mem_erase.mpr ⟨Ne.symm ne,j⟩) (mem_erase.mpr ⟨Ne.symm ne,l⟩)

theorem repeatLine (lin : Linear Q) (cov : Covers Q) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (ext : x ∉ J) (blocked : ∀ y ∈ J, ¬ link Q x y) (many : degree Q x < J.card) :
    ∃ T ∈ atPt (tri Q) x, ∃ y ∈ J, ∃ z ∈ J, y ≠ z ∧ y ∈ T ∧ z ∈ T := by
  have wit (y : P) (hy : y ∈ J) := missing lin cov cap
    (show x ≠ y by rintro rfl; exact ext hy) (blocked y hy)
  choose! f hf hr using wit
  have n : ¬ Set.InjOn f J := by
    intro g
    have le : J.image f ⊆ atPt (tri Q) x := by
      intro T ht
      obtain ⟨y,h,rfl⟩ := mem_image.mp ht
      exact hf y h
    exact many.not_ge ((card_image_iff.mpr g) ▸ card_le_card le)
  unfold Set.InjOn at n
  push Not at n
  obtain ⟨y,hy,z,hz,e,d⟩ := n
  exact ⟨f y,hf y hy,y,hy,z,hz,d,hr y hy,by rw [e]; exact hr z hz⟩

theorem leafLinks (lin : Linear Q) (cov : Covers Q) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (ext : x ∉ J) (size : J.card = 4) (one : degree Q x = 1) :
    ∃ i ∈ J, ∃ j ∈ J, i ≠ j ∧ link Q x i ∧ link Q x j := by
  obtain ⟨T,e⟩ := card_eq_one.mp one
  change atPt (tri Q) x = {T} at e
  have atx : T ∈ atPt (tri Q) x := by rw [e]; simp
  have m := (mem_filter.mp atx).2
  have k := (mem_filter.mp (mem_filter.mp atx).1).2
  have lb : 1 < (J \ T.erase x).card := by
    have := le_card_sdiff (s:=T.erase x) (t:=J)
    rw [card_erase_of_mem m] at this
    omega
  have adj (i) (hi : i ∈ J \ T.erase x) : link Q x i := by
    obtain ⟨u,n⟩ := mem_sdiff.mp hi
    have ne : x ≠ i := by rintro rfl; exact ext u
    by_contra miss
    obtain ⟨V,h,j⟩ := missing lin cov cap ne miss
    rw [e,mem_singleton] at h
    exact n (mem_erase.mpr ⟨ne.symm,h ▸ j⟩)
  obtain ⟨i,hi,j,hj,d⟩ := one_lt_card.mp lb
  exact ⟨i,(mem_sdiff.mp hi).1,j,(mem_sdiff.mp hj).1,d,adj i hi,adj j hj⟩
end Five
end EFL13M33Three.Outside.Regular.Leaf
