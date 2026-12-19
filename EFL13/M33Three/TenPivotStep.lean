module
public import EFL13.M33Three.TenLinkedResidual

@[expose] public section
namespace EFL13M33Three.TenPivot
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Finset

/-- All residual lines are present in the physical instance. Thus a pivot can be promoted to the core. -/
def Sol (k : Nat) (C U : Family) : Prop :=
  ∀ D : Family, D.card=k → D ⊆ U → Linear D →
    ∀ P : Family, Linear P → (∀ L ∈ P, 2≤L.card) → C ⊆ P → D ⊆ P →
    (∀ L ∈ P, 3≤L.card → L ∈ C ∪ D) → Colorable P

private theorem lin_image {F : Family} (e : Equiv.Perm (Fin 13)) (lin : Linear F) : Linear (permFamily e F) := by
  intro A ha B hb ne
  obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hb
  rw [← map_inter,card_map]
  exact lin _ hx _ hy (fun eq => ne (eq ▸ rfl))

/-- If the residual meets the next orbit, move a member to the pivot and erase it.
Otherwise the entire orbit can be removed from the search domain. -/
theorem step {k : Nat} {C U O B : Family} {p : Line}
    (moves : ∀ X ∈ O, ∃ e : Equiv.Perm (Fin 13), X.map e.toEmbedding=p ∧
      permFamily e C=C ∧ permFamily e U ⊆ U)
    (allowed : ∀ X ∈ U, X ≠ p → (X ∩ p).card≤1 → X ∈ B)
    (take : Sol k (insert p C) B) (skip : Sol (k+1) C (U \ O)) : Sol (k+1) C U := by
  classical
  intro D num sub linear P lin sz old present cover
  by_cases meets : ∃ X ∈ D, X ∈ O
  · obtain ⟨X,xd,xo⟩ := meets
    obtain ⟨e,ex,fixC,fixU⟩ := moves X xo
    let D' := permFamily e D
    have pivot : p ∈ D' := ex ▸ mem_image_of_mem _ xd
    have ds : D' ⊆ U := (image_subset_image sub).trans fixU
    have dl := lin_image e linear
    have plen : D'.card=k+1 := by
      simpa only [D',permFamily,card_image_of_injective _ (map_injective _)] using num
    have pin : D' ⊆ permFamily e P := image_subset_image present
    have old' : C ⊆ permFamily e P := fixC ▸ image_subset_image (f:=fun L : Line => L.map e.toEmbedding) old
    apply colorable_of_permFamily e
    apply take (D'.erase p) (by rw [card_erase_of_mem pivot,plen]; omega)
    · intro L hl
      obtain ⟨ne,inside⟩ := mem_erase.mp hl
      exact allowed _ (ds inside) ne (dl _ inside _ pivot ne)
    · exact fun A ha B hb => dl A (mem_of_mem_erase ha) B (mem_of_mem_erase hb)
    · exact lin_image e lin
    · intro L hl
      obtain ⟨Y,hy,rfl⟩ := mem_image.mp hl
      simpa using sz Y hy
    · exact insert_subset (pin pivot) old'
    · exact (erase_subset _ _).trans pin
    · intro L hl big
      obtain ⟨Y,hy,eq⟩ := mem_image.mp hl
      subst L
      have choice := cover Y hy (by simpa using big)
      rcases mem_union.mp choice with hc|hd
      · have : Y.map e.toEmbedding ∈ permFamily e C := mem_image_of_mem _ hc
        exact mem_union_left _ (mem_insert_of_mem (fixC ▸ this))
      · by_cases eq : Y.map e.toEmbedding=p
        · exact mem_union_left _ (eq ▸ mem_insert_self _ _)
        · exact mem_union_right _ (mem_erase.mpr ⟨eq,mem_image_of_mem _ hd⟩)
  · apply skip D num _ linear P lin sz old present cover
    exact fun L h => mem_sdiff.mpr ⟨sub h,fun ho => meets ⟨L,h,ho⟩⟩

theorem no_domain {C : Family} : Sol 5 C ∅ := by
  intro D num sub
  have empty := subset_empty.mp sub
  simp [empty] at num
end EFL13M33Three.TenPivot
