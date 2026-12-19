module
public import EFL13.M33Three.ShortLeaves
@[expose] public section
namespace EFL13M33Three.Outside.ShortPure
open EFL13Geometry EFL13Completion Regular Finset

/-- At most two earlier columns block at most two rows per point. -/
theorem nextColumn {α : Type} [Fintype α] [DecidableEq α] (n : Fintype.card α = 3)
    (D : Line) (four : 4 ≤ D.card) (F : α → Line)
    (row : ∀ a, (F a).card ≤ 2)
    (col : ∀ p ∈ D, ∃ a, p ∉ F a) :
    ∃ f : α → Fin 13, Function.Injective f ∧ ∀ a, f a ∈ D \ F a := by
  let A := fun a => D \ F a
  apply (all_card_le_biUnion_card_iff_existsInjective' A).mp
  intro I
  by_cases all : I = univ
  · subst I
    have sub : D ⊆ univ.biUnion A := by
      intro p hp
      obtain ⟨a,ha⟩ := col p hp
      exact mem_biUnion.mpr ⟨a,mem_univ _,mem_sdiff.mpr ⟨hp,ha⟩⟩
    rw [card_univ,n]
    exact (by omega : 3 ≤ D.card).trans (card_le_card sub)
  have size := card_lt_card (show I ⊂ univ from ssubset_univ_iff.mpr all)
  rw [card_univ,n] at size
  by_cases empty : I.card = 0
  · omega
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < I.card)
  have sub : D \ F a ⊆ I.biUnion A := fun _ h => mem_biUnion.mpr ⟨a,ha,h⟩
  have le := card_le_card sub
  have := row a
  have := le_card_sdiff (t:=D) (s:=F a)
  omega

theorem threeColumns {α : Type} [Fintype α] [DecidableEq α] (n : Fintype.card α = 3)
    (A B D : Line) (ha : 4 ≤ A.card) (hb : 4 ≤ B.card) (hd : 4 ≤ D.card) :
    ∃ f g h : α → Fin 13, Function.Injective f ∧ Function.Injective g ∧ Function.Injective h ∧
      ∀ a, f a ∈ A ∧ g a ∈ B ∧ h a ∈ D ∧ f a ≠ g a ∧ f a ≠ h a ∧ g a ≠ h a := by
  have different (f g : α → Fin 13) (fi : Function.Injective f) (gi : Function.Injective g)
      (p : Fin 13) : ∃ a, p ∉ ({f a,g a} : Line) := by
    let T := fun u : α → Fin 13 => univ.filter (fun a => u a = p)
    have one (u : α → Fin 13) (inj : Function.Injective u) : (T u).card ≤ 1 :=
      card_le_one.mpr (fun _ x _ y => inj ((mem_filter.mp x).2.trans (mem_filter.mp y).2.symm))
    obtain ⟨a,_,m⟩ := exists_mem_notMem_of_card_lt_card
      (show (T f ∪ T g).card < (univ : Finset α).card by
        rw [card_univ,n]
        have := card_union_le (T f) (T g)
        have := one f fi
        have := one g gi
        omega)
    simp only [T,mem_union,mem_filter,mem_univ,true_and,not_or] at m
    exact ⟨a,by simp [Ne.symm m.1,Ne.symm m.2]⟩
  obtain ⟨a,_⟩ := card_pos.mp (show 0 < (univ : Finset α).card by rw [card_univ,n]; decide)
  obtain ⟨f,fi,fa⟩ := nextColumn n A ha (fun _ => ∅) (by simp) (fun _ _ => ⟨a,by simp⟩)
  obtain ⟨g,gi,gb⟩ := nextColumn n B hb (fun a => {f a}) (by simp) (fun p _ => by
    simpa using different f f fi fi p)
  obtain ⟨h,hi,hc⟩ := nextColumn n D hd (fun a => {f a,g a})
    (fun a => (card_insert_le _ _).trans (by simp)) (fun p _ => different f g fi gi p)
  refine ⟨f,g,h,fi,gi,hi,fun r => ?_⟩
  have F := fa r
  have G := gb r
  have H := hc r
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at F G H
  exact ⟨F.1,G.1,H.1,Ne.symm G.2,Ne.symm H.2.1,Ne.symm H.2.2⟩
end EFL13M33Three.Outside.ShortPure
