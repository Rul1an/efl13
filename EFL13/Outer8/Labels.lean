module
public import EFL13.Outer8.Geometric
public import EFL13.Rank5Local.K8Normalize
@[expose] public section
namespace EFLOuter8
open Finset EFLMask EFL13Geometry EFL13RankSixCatalogue
abbrev outPoint : Pt ↪ LL.P := ⟨fun x => ⟨5+x.val,by omega⟩,
  fun x y h => Fin.ext (by have := congrArg Fin.val h;change 5+x.val = 5+y.val at this;omega)⟩
def base : LL.Line := decode 13 31
def anchor (i : Fin 5) : LL.P := ⟨i.val,by omega⟩
theorem partition : ∀ z : LL.P, z ∈ base ↔ ∀ x : Pt, outPoint x ≠ z := by decide +kernel
theorem anchors : base = univ.image anchor := by decide +kernel

theorem reindex (q : Equiv.Perm Pt) (j : Pt ↪ LL.P) (F : Finset LL.Line) :
    projected (q.symm.toEmbedding.trans j) F = move q (projected j F) := by
  classical
  have block (M : LL.Line) : cut (q.symm.toEmbedding.trans j) M = (cut j M).map q.toEmbedding := by
    ext x
    obtain ⟨y,rfl⟩ := q.surjective x
    simp [cut]
  ext b
  constructor
  · intro h
    obtain ⟨hm,sz⟩ := mem_filter.mp h
    obtain ⟨M,m,rfl⟩ := mem_image.mp hm
    rw [block] at sz ⊢
    exact mem_image.mpr ⟨cut j M,mem_filter.mpr ⟨mem_image.mpr ⟨M,m,rfl⟩,by simpa using sz⟩,rfl⟩
  · intro h
    obtain ⟨a,ma,rfl⟩ := mem_image.mp h
    obtain ⟨hm,sz⟩ := mem_filter.mp ma
    obtain ⟨M,m,rfl⟩ := mem_image.mp hm
    exact mem_filter.mpr ⟨mem_image.mpr ⟨M,m,block M⟩,by simpa using sz⟩

theorem normal_labels {F : Finset LL.Line} {L : LL.Line} (g : LL.Space F) (five : L.card = 5)
    (cap : ∀ M ∈ F, M ≠ L → M.card ≤ 4) (lo : (EFL13Rank5.H67 F L).card ≤ 1) :
    ∃ (p : Equiv.Perm LL.P), base.map p.toEmbedding = L ∧ ∃ n ∈ lowSpaces,
      projected outPoint (permFamily p.symm F) = sys n.2 := by
  classical
  obtain ⟨j,out,q,n,mem,canon⟩ := geometric g five cap lo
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
end EFLOuter8
