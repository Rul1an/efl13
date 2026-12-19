module
public import EFL13.Outer8.AllShapes
@[expose] public section
namespace EFLOuter8
open Finset EFLMask EFLRestColours EFL13Geometry EFL13RankSixCatalogue
theorem all_labels {F : Finset LL.Line} {L : LL.Line} (g : LL.Space F) (five : L.card = 5)
    (cap : ∀ M ∈ F, M ≠ L → M.card ≤ 4) :
    ∃ (p : Equiv.Perm LL.P), base.map p.toEmbedding = L ∧ ∃ n ∈ allSpaces,
      projected outPoint (permFamily p.symm F) = sys n.2 := by
  classical
  obtain ⟨j,out,q,n,mem,canon⟩ := all_geometric g five cap
  let k := q.symm.toEmbedding.trans j
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair (fun x => outPoint x) (fun x => k x) outPoint.injective k.injective
  have outside : ∀ x, p (outPoint x) ∉ L := fun x => hp x ▸ out (q.symm x)
  have size : base.card = 5 := by decide +kernel
  have image : base.map p.toEmbedding = L := by
    apply eq_of_subset_of_card_le _ (by rw [card_map,size,five])
    have incl : L ⊆ base.map p.toEmbedding := by
      intro z zl
      obtain ⟨y,rfl⟩ := p.surjective z
      apply mem_map.mpr
      refine ⟨y,(partition y).mpr ?_,rfl⟩
      intro x e
      exact outside x (e ▸ zl)
    exact (eq_of_subset_of_card_le incl (by rw [card_map,size,five])).symm.subset
  refine ⟨p,image,n,mem,?_⟩
  have block (M : LL.Line) : cut outPoint (M.map p.symm.toEmbedding) = cut k M := by
    ext x
    rw [mem_cut,mem_cut,← hp x]
    constructor
    · rintro h
      obtain ⟨v,hv,e⟩ := mem_map.mp h
      have eq : v = p (outPoint x) := by simpa using congrArg p e
      exact eq ▸ hv
    · intro h
      exact mem_map.mpr ⟨_,h,p.symm_apply_apply _⟩
  have eq : projected outPoint (permFamily p.symm F) = projected k F := by
    unfold projected permFamily
    simp only [Finset.image_image,Function.comp_def,block]
  exact eq.trans ((reindex q j F).trans canon)

theorem all_code {F : Finset LL.Line} {L : LL.Line} (g : LL.Space F) (lf : L ∈ F) (five : L.card = 5)
    (cap : ∀ M ∈ F, M ≠ L → M.card ≤ 4) :
    ∃ (p : Equiv.Perm LL.P), ∃ n ∈ allSpaces, ∃ key : Nat → Fin 6,
      Owner (permFamily p.symm F) n.2 key ∧
      permFamily p.symm F = rawFamily (lineMasks n.2 (pack n.2 key)) := by
  obtain ⟨p,image,n,mem,proj⟩ := all_labels g five cap
  have bf : base ∈ permFamily p.symm F := mem_image.mpr ⟨L,lf,by rw [← image];simp [map_map]⟩
  obtain ⟨key,owner,eq⟩ := encoded (EFL13R6Brug.space_perm p.symm g) bf proj (all_bound n mem)
  exact ⟨p,n,mem,key,owner,eq⟩

end EFLOuter8
