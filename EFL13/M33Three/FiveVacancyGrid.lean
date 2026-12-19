module
public import Mathlib.Data.Fintype.Prod
public import EFL13.BKWResult
public import EFL13.M33Three.FiveVacancyHall

@[expose] public section

namespace EFL13M33Three.Vacancy
open Finset
variable {X C I : Type} [Fintype X] [Fintype C] [DecidableEq C] [Fintype I]

/-- Every column has at least k choices. A shade occurs in at most k columns.
A proper bipartite edge colouring of the trimmed lists supplies k transversal rows. -/
theorem grid (opts : X → Finset C) (k : ℕ) (pos : 0 < k)
    (wide : ∀ x, k ≤ (opts x).card)
    (thin : ∀ c, (univ.filter fun x => c ∈ opts x).card ≤ k)
    (few : Fintype.card I ≤ k) :
    ∃ f : I → X → C, (∀ i x, f i x ∈ opts x) ∧
      (∀ i, Function.Injective (f i)) ∧ ∀ x, Function.Injective (fun i => f i x) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0,pos⟩⟩
  choose S sub sz using fun x => exists_subset_card_eq (wide x)
  let E := (univ : Finset (X × C)).filter fun e => e.2 ∈ S e.1
  have bound (e) (_ : e ∈ E) : max (BKW.degL E e.1) (BKW.degR E e.2) ≤
      (univ : Finset (Fin k)).card := by
    rw [card_univ,Fintype.card_fin]
    apply max_le
    · have h : E.filter (fun d => d.1 = e.1) ⊆ (S e.1).image (Prod.mk e.1) := by
        rintro ⟨x,c⟩ hm
        obtain ⟨hc,eq⟩ := mem_filter.mp hm
        change x = e.1 at eq
        subst x
        exact mem_image.mpr ⟨c,(mem_filter.mp hc).2,rfl⟩
      exact (card_le_card h).trans (card_image_le.trans (sz _).le)
    · have h : E.filter (fun d => d.2 = e.2) ⊆
          (univ.filter fun x => e.2 ∈ opts x).image (fun x => (x,e.2)) := by
        rintro ⟨x,c⟩ hm
        obtain ⟨hc,eq⟩ := mem_filter.mp hm
        change c = e.2 at eq
        subst c
        exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,sub x (mem_filter.mp hc).2⟩,rfl⟩
      exact (card_le_card h).trans (card_image_le.trans (thin _))
  obtain ⟨b,_,bip⟩ := BKW.list_edge_colouring E (fun _ => (univ : Finset (Fin k))) bound
  have mem (x) (c) (h : c ∈ S x) : (x,c) ∈ E := mem_filter.mpr ⟨mem_univ _,h⟩
  let label (i : I) := Fin.castLE few (Fintype.equivFin I i)
  have pick (i : I) (x : X) : ∃ c ∈ S x, b (x,c) = label i := by
    have inj : Set.InjOn (fun c => b (x,c)) (S x) := by
      intro c hc d hd eq
      by_contra ne
      exact bip _ (mem _ _ hc) _ (mem _ _ hd) (fun h => ne (Prod.mk.inj h).2) (.inl rfl) eq
    have all : (S x).image (fun c => b (x,c)) = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_image_of_injOn inj,sz,card_univ,Fintype.card_fin]
    exact mem_image.mp (show label i ∈ (S x).image (fun c => b (x,c)) by rw [all];simp)
  choose f valid id using pick
  refine ⟨f,fun i x => sub x (valid i x),?_,?_⟩
  · intro i x y eq
    by_contra ne
    exact bip _ (mem _ _ (valid i x)) _ (mem _ _ (valid i y))
      (fun h => ne (Prod.mk.inj h).1) (.inr eq) ((id i x).trans (id i y).symm)
  · intro x i j eq
    change f i x = f j x at eq
    have le : label i = label j := by rw [← id i x,← id j x,eq]
    exact (Fintype.equivFin I).injective (Fin.ext (congrArg (fun z : Fin k => z.val) le))

theorem twoRows (opts : X → Finset C) (three : Fintype.card X = 3)
    (wide : ∀ x, 2 ≤ (opts x).card)
    (absent : ∀ c, ∃ x, c ∉ opts x) (few : Fintype.card I ≤ 2) :
    ∃ f : I → X → C, (∀ i x, f i x ∈ opts x) ∧
      (∀ i, Function.Injective (f i)) ∧ ∀ x, Function.Injective (fun i => f i x) := by
  classical
  refine grid opts 2 (by decide) wide ?_ few
  intro c
  obtain ⟨x,h⟩ := absent c
  have strict : (univ.filter fun y => c ∈ opts y) ⊂ univ :=
    ⟨subset_univ _,fun sub => h (mem_filter.mp (sub (mem_univ x))).2⟩
  have lt := card_lt_card strict
  rw [card_univ,three] at lt
  omega

end EFL13M33Three.Vacancy
