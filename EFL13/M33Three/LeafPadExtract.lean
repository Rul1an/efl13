module
public import EFL13.M33Three.LeafPadHall
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pad
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {p q : P} {D : Finset C} {J : Finset (C ⊕ C)}

structure Choice (Q : Family) (p : P) (L : Line) : Prop where
  out : p ∉ L
  six : L.card = 6
  two : (weak Q ∩ L).card = 2
  three : 3 ≤ (high Q \ L).card

theorem extract (s : Plan Q D) (zero : degree Q p = 0)
    {f : C ⊕ C → P} (inj : Function.Injective f) (good : ∀ j, f j ∈ slot Q p c D j) :
    Choice Q p (univ.image fun i : C => f (.inl i)) := by
  let U := fun i : C => f (.inl i)
  let V := fun i : C => f (.inr i)
  let B := univ.image U
  have iv : Function.Injective V := fun _ _ h => Sum.inr.inj (inj h)
  have iu : Function.Injective U := fun _ _ h => Sum.inl.inj (inj h)
  have dis (i) : V i ∉ B := by
    intro m
    obtain ⟨j,_,e⟩ := mem_image.mp m
    have := inj (show f (.inl j) = f (.inr i) from e)
    cases this
  have lo (i) (m : i ∈ D) : V i ∈ weak Q := by
    simpa [V,slot,m] using good (.inr i)
  have up (i) (m : i ∉ D) : V i ∈ high Q := by
    simpa [V,slot,m] using good (.inr i)
  have full : univ.image f = univ.erase p := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      cases j with
      | inl i => exact (mem_filter.mp (good (.inl i))).1
      | inr i =>
        refine mem_erase.mpr ⟨?_,mem_univ _⟩
        change V i ≠ p
        intro e
        by_cases m : i ∈ D
        · have := (mem_filter.mp (lo i m)).2
          rw [e,zero] at this
          omega
        have := (mem_filter.mp (up i m)).2
        rw [e,zero] at this
        omega
    rw [card_image_of_injective _ inj,card_erase_of_mem (mem_univ p)]
    simp [C,P]
  have eq : weak Q ∩ B = weak Q \ D.image V := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,b⟩ := mem_inter.mp hx
      refine mem_sdiff.mpr ⟨a,?_⟩
      intro m
      obtain ⟨i,_,rfl⟩ := mem_image.mp m
      exact dis _ b
    intro hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    have d := (mem_filter.mp a).2
    have m : x ∈ univ.image f := by rw [full]; exact mem_erase.mpr ⟨by grind,mem_univ _⟩
    refine mem_inter.mpr ⟨a,?_⟩
    obtain ⟨j,_,e⟩ := mem_image.mp m
    cases j with
    | inl i => exact mem_image.mpr ⟨i,mem_univ _,e⟩
    | inr i =>
      have h : V i = x := e
      by_cases k : i ∈ D
      · exact (b (mem_image.mpr ⟨i,k,h⟩)).elim
      have := (mem_filter.mp (up i k)).2
      rw [h,d] at this
      omega
  change Choice Q p B
  constructor
  · intro m
    obtain ⟨i,_,e⟩ := mem_image.mp m
    exact (mem_erase.mp (mem_filter.mp (good (.inl i))).1).1 e
  · rw [show B = univ.image U from rfl,card_image_of_injective _ iu,card_univ,Fintype.card_fin]
  · have sub : D.image V ⊆ weak Q := by
      intro x hx
      obtain ⟨i,m,rfl⟩ := mem_image.mp hx
      exact lo i m
    rw [eq,card_sdiff_of_subset sub,card_image_of_injective _ iv,s.two]
    omega
  have sub : Dᶜ.image V ⊆ high Q \ B := by
    intro x hx
    obtain ⟨i,m,rfl⟩ := mem_image.mp hx
    exact mem_sdiff.mpr ⟨up i (mem_compl.mp m),dis _⟩
  have := card_le_card sub
  rw [card_image_of_injective _ iv,card_compl,Fintype.card_fin] at this
  have := s.few
  omega

end Pad
end EFL13M33Three.Outside.Regular.Leaf
