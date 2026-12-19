module
public import EFL13.ShortEightCases.DualEight
public import EFL13.ShortEightCases.FastEight
public import Mathlib.Logic.Equiv.Basic
@[expose] public section

namespace EFLShortEight
open Finset EFL13Geometry EFLShortQuadNine EFL13Completion EFL13RankSixCatalogue

private def fiber {Q : Family} (l : Label ≃ ↥(quads Q)) (B : Block) : Line :=
  univ.filter (fun x => dualBlock l x = B)

private theorem fiber_large {Q : Family} (lin : Linear Q)
    (l : Label ≃ ↥(quads Q)) {B : Block} (big : 2 ≤ B.card) :
    (fiber l B).card = if B ∈ dualBlocks l then 1 else 0 := by
  have bound : (fiber l B).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro x hx y hy
    obtain ⟨p,hp,h2⟩ := exists_subset_card_eq big
    have e : dualBlock l x = B := (mem_filter.mp hx).2
    have f : dualBlock l y = B := (mem_filter.mp hy).2
    exact dual_block_pair_unique lin l h2 (e.symm ▸ hp) (f.symm ▸ hp)
  by_cases h : B ∈ dualBlocks l
  · obtain ⟨x,_,e⟩ := mem_image.mp (mem_filter.mp h).1
    have pos : 0 < (fiber l B).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    simp only [h,ite_true]
    omega
  · have eq : fiber l B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact h (mem_filter.mpr ⟨mem_image.mpr ⟨x,mem_univ _,(mem_filter.mp hx).2⟩,big⟩)
    simp [eq,h]

private theorem fiber_single {Q : Family} (lin : Linear Q)
    (l : Label ≃ ↥(quads Q)) (i : Label) :
    (fiber l {i}).card + slots (dualBlocks l) i = 4 := by
  let L := (l i).val
  let T := L.filter (fun x => 2 ≤ (dualBlock l x).card)
  have im : T.image (dualBlock l) = (dualBlocks l).filter (i ∈ ·) := by
    ext B
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image.mpr ⟨x,mem_univ _,rfl⟩,
        (mem_filter.mp hx).2⟩,mem_dualBlock.mpr (mem_filter.mp hx).1⟩
    · intro h
      obtain ⟨hc,ib⟩ := mem_filter.mp h
      obtain ⟨x,_,e⟩ := mem_image.mp (mem_filter.mp hc).1
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_dualBlock.mp (e.symm ▸ ib),
        e.symm ▸ (mem_filter.mp hc).2⟩,e⟩
  have inj : (↑T : Set (Fin 13)).InjOn (dualBlock l) := by
    intro x hx y _ e
    obtain ⟨p,hp,h2⟩ := exists_subset_card_eq (mem_filter.mp hx).2
    exact dual_block_pair_unique lin l h2 hp (e ▸ hp)
  have eq : T.card = slots (dualBlocks l) i := by
    unfold slots
    rw [← im,card_image_of_injOn inj]
  have sf : fiber l {i} = L.filter (fun x => ¬ 2 ≤ (dualBlock l x).card) := by
    ext x
    constructor
    · intro h
      have e : dualBlock l x = {i} := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨mem_dualBlock.mp (e.symm ▸ mem_singleton_self _),by simp [e]⟩
    · intro h
      obtain ⟨xl,sz⟩ := mem_filter.mp h
      have sub : ({i} : Block) ⊆ dualBlock l x := singleton_subset_iff.mpr (mem_dualBlock.mpr xl)
      have e := eq_of_subset_of_card_le sub (by rw [card_singleton]; omega)
      exact mem_filter.mpr ⟨mem_univ _,e.symm⟩
  have e := card_filter_add_card_filter_not (s := L) (p := fun x => 2 ≤ (dualBlock l x).card)
  change T.card + (L.filter (fun x => ¬ 2 ≤ (dualBlock l x).card)).card = L.card at e
  rw [← sf,eq,show L.card = 4 from (mem_filter.mp (l i).property).2] at e
  omega

private theorem equal_fibers {Q R : Family} (l : Label ≃ ↥(quads Q)) (r : Label ≃ ↥(quads R))
    (lin : Linear Q) (rlin : Linear R) (matchC : dualBlocks l = dualBlocks r) :
    ∀ B, (fiber l B).card = (fiber r B).card := by
  have ne0 (B : Block) (n : B ≠ ∅) : (fiber l B).card = (fiber r B).card := by
    by_cases h : 2 ≤ B.card
    · rw [fiber_large lin l h, fiber_large rlin r h, matchC]
    · have he : B.card = 1 := by
        have b := card_pos.mpr (nonempty_iff_ne_empty.mpr n)
        omega
      obtain ⟨i,rfl⟩ := card_eq_one.mp he
      have l1 := fiber_single lin l i
      have r1 := fiber_single rlin r i
      rw [matchC] at l1
      omega
  intro B
  by_cases h : B = ∅
  · subst B
    have sum_l : (∑ A : Block, (fiber l A).card) = 13 := by
      exact (card_eq_sum_card_fiberwise (s := (univ : Line)) (t := (univ : Finset Block))
        (f := dualBlock l) (fun _ _ => mem_univ _)).symm.trans (by simp)
    have sum_r : (∑ A : Block, (fiber r A).card) = 13 := by
      exact (card_eq_sum_card_fiberwise (s := (univ : Line)) (t := (univ : Finset Block))
        (f := dualBlock r) (fun _ _ => mem_univ _)).symm.trans (by simp)
    have a := sum_erase_add (univ : Finset Block) (fun A => (fiber l A).card) (mem_univ ∅)
    have b := sum_erase_add (univ : Finset Block) (fun A => (fiber r A).card) (mem_univ ∅)
    rw [sum_l] at a
    rw [sum_r] at b
    have e := sum_congr (s₁ := (univ : Finset Block).erase ∅) rfl
      (fun A h => ne0 A (ne_of_mem_erase h))
    omega
  · exact ne0 B h

/-- All multiple-quad point incidences already determine the quad skeleton
up to a permutation of the 13 points. Singleton and empty incidence
classes are fixed by the quad capacities and total number of points. -/
theorem quad_skeleton_transport {Q R : Family} (l : Label ≃ ↥(quads Q))
    (r : Label ≃ ↥(quads R)) (lin : Linear Q) (rlin : Linear R)
    (matchC : dualBlocks l = dualBlocks r) :
    ∃ p : Equiv.Perm (Fin 13), ∀ i, (l i).val.map p.toEmbedding = (r i).val := by
  let f (B : Block) : {x // dualBlock l x = B} ≃ {x // dualBlock r x = B} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype,Fintype.card_subtype]
      exact equal_fibers l r lin rlin matchC B)
  let p := Equiv.ofFiberEquiv f
  refine ⟨p,fun i => ?_⟩
  have e (x : Fin 13) : dualBlock r (p x) = dualBlock l x := Equiv.ofFiberEquiv_map f x
  ext y
  constructor
  · intro h
    obtain ⟨x,xl,rfl⟩ := mem_map.mp h
    exact mem_dualBlock.mp ((e x).symm ▸ mem_dualBlock.mpr xl)
  · intro h
    have b := (e (p.symm y))
    rw [Equiv.apply_symm_apply] at b
    exact mem_map.mpr ⟨p.symm y,mem_dualBlock.mp (b ▸ mem_dualBlock.mpr h),p.apply_symm_apply y⟩

def TripleWitnesses (R : Family) : Prop :=
  ∀ T : Line, T.card = 3 → (∀ L ∈ quads R, (T ∩ L).card ≤ 1) →
    EFL13Completion.Colorable (completion (insert T (quads R)))

theorem color_of_quad_representative {Q R : Family} (rk : kindsWithTriple Q)
    (lin : Linear Q) (rlin : Linear R) (t1 : count Q 3 = 1)
    (l : Label ≃ ↥(quads Q)) (r : Label ≃ ↥(quads R))
    (matchC : dualBlocks l = dualBlocks r) (w : TripleWitnesses R) :
    EFL13Completion.Colorable Q := by
  obtain ⟨p,hp⟩ := quad_skeleton_transport l r lin rlin matchC
  obtain ⟨T,ht⟩ := card_eq_one.mp t1
  have tmem : T ∈ Q.filter (·.card = 3) := ht ▸ mem_singleton_self _
  obtain ⟨tq,tc⟩ := mem_filter.mp tmem
  let U := T.map p.toEmbedding
  have uq (L : Line) (lq : L ∈ quads R) :
      ∃ M ∈ quads Q, M.map p.toEmbedding = L := by
    let i := r.symm ⟨L,lq⟩
    exact ⟨(l i).val,(l i).property,(hp i).trans
      (congrArg Subtype.val (r.apply_symm_apply ⟨L,lq⟩))⟩
  have uv : ∀ L ∈ quads R, (U ∩ L).card ≤ 1 := by
    intro L lq
    obtain ⟨M,mq,rfl⟩ := uq L lq
    have ne : T ≠ M := by
      intro e
      have c := (mem_filter.mp mq).2
      rw [← e,tc] at c
      omega
    change (T.map p.toEmbedding ∩ M.map p.toEmbedding).card ≤ 1
    rw [← map_inter,card_map]
    exact lin T tq M (mem_filter.mp mq).1 ne
  have wcol := w U (by simpa [U] using tc) uv
  apply colorable_of_permFamily p
  apply EFL13Completion.restrict _ wcol
  intro V hv
  obtain ⟨M,mq,rfl⟩ := mem_image.mp hv
  rcases rk M mq with two | three | four
  · apply mem_union_right
    refine mem_missing.mpr ⟨(card_map _).trans two,?_⟩
    intro L hl bad
    have core : ∃ J ∈ Q, (3 ≤ J.card) ∧ J.map p.toEmbedding = L := by
      rcases mem_insert.mp hl with rfl | lq
      · exact ⟨T,tq,by omega,rfl⟩
      · obtain ⟨J,jq,je⟩ := uq L lq
        have c := (mem_filter.mp jq).2
        exact ⟨J,(mem_filter.mp jq).1,by omega,je⟩
    obtain ⟨J,jq,sj,rfl⟩ := core
    have ne : M ≠ J := by intro e; rw [e] at two; omega
    have s : M ⊆ J := by
      intro x xm
      obtain ⟨y,yj,eq⟩ := mem_map.mp (bad (mem_map.mpr ⟨x,xm,rfl⟩))
      exact (p.injective eq) ▸ yj
    have bound := card_le_card (show M ⊆ M ∩ J from fun x xm => mem_inter.mpr ⟨xm,s xm⟩)
    have low := lin M mq J jq ne
    omega
  · apply subset_completion
    have me : M ∈ Q.filter (·.card = 3) := mem_filter.mpr ⟨mq,three⟩
    rw [ht,mem_singleton] at me
    exact mem_insert.mpr (Or.inl (congrArg (fun A : Line => A.map p.toEmbedding) me))
  · apply subset_completion
    let i := l.symm ⟨M,mem_filter.mpr ⟨mq,four⟩⟩
    have e : (l i).val = M := congrArg Subtype.val (l.apply_symm_apply ⟨M,mem_filter.mpr ⟨mq,four⟩⟩)
    have mp : M.map p.toEmbedding = (r i).val := by rw [← e,hp]
    exact mem_insert_of_mem (mp.symm ▸ (r i).property)

end EFLShortEight
