module
public import EFL13.M33Three.LeafMatchBlocks
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace DoubleStar
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {x y z p : P} {U V W T D : Line} {B S : Family} {f : Line → Line}

structure Partners (H B : Family) (f : Line → Line) : Prop where
  range : H.image f = B
  inj : Set.InjOn f ↑H
  clean : ∀ T ∈ H, Disjoint T (f T)

theorem split (m : Partners H B f) (h : H.card = 4) (r : R.card = 3)
    (sub : S ⊆ H ∪ B ∪ R) (u : U ∈ H) (i : D ∈ R) (j : T ∈ R)
    (left : Disjoint U D) (right : Disjoint (f U) T) : Six S := by
  let pairs := fun L : Line => ({L,f L} : Family)
  let rest := share U (f U) D T
  let M := (H.erase U).image pairs ∪ R.image rest
  have bound : M.card ≤ 6 := by
    have := card_union_le ((H.erase U).image pairs) (R.image rest)
    have h1 := card_image_le (s:=H.erase U) (f:=pairs)
    have h2 := card_image_le (s:=R) (f:=rest)
    rw [card_erase_of_mem u,h] at h1
    unfold M
    omega
  have clean (F) (hf : F ∈ M) : Separate F := by
    rcases mem_union.mp hf with a|b
    · obtain ⟨L,hL,rfl⟩ := mem_image.mp a
      have c := m.clean L (mem_erase.mp hL).2
      have d := c.symm
      intro A a X x ne
      simp only [pairs,mem_insert,mem_singleton] at a x
      grind only
    obtain ⟨L,_,rfl⟩ := mem_image.mp b
    exact shared (m.clean U u) left right L
  have both (X) (hx : X ∈ H) (L) (hl : L = X ∨ L = f X) : ∃ F ∈ M, L ∈ F := by
    by_cases ne : X = U
    · subst X
      rcases hl with rfl|rfl
      · exact ⟨rest D,mem_union_right _ (mem_image_of_mem rest i),by simp [rest,share]⟩
      exact ⟨rest T,mem_union_right _ (mem_image_of_mem rest j),by simp [rest,share]⟩
    exact ⟨pairs X,mem_union_left _ (mem_image_of_mem pairs (mem_erase.mpr ⟨ne,hx⟩)),
      by simpa only [pairs,mem_insert,mem_singleton] using hl⟩
  apply byBlocks M bound clean
  intro L l
  rcases mem_union.mp (sub l) with q|q
  · rcases mem_union.mp q with a|b
    · exact both L a L (.inl rfl)
    rw [← m.range] at b
    obtain ⟨X,hx,rfl⟩ := mem_image.mp b
    exact both X hx _ (.inr rfl)
  exact ⟨rest L,mem_union_right _ (mem_image_of_mem rest q),mem_insert_self _ _⟩

end DoubleStar
end EFL13M33Three.Outside.Regular.Leaf
