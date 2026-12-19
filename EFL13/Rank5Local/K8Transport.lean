module
public import EFL13.Rank5Local.K8CatalogBridge
@[expose] public section

namespace EFLK8Transport
open Finset LL EFLK8Rows EFLK8Rows.Encode EFLK8Packing EFLMask

abbrev Idx := Fin 28
abbrev X := Fin 8

def mark (ms : List Nat) (a : Nat) (i : Idx) := owned ms a i.val = true

/-- A raw encoding contains these four types of lines, even before checking its legality. -/
def generated (ms : List Nat) (M : Line) : Prop :=
  M = fixed ∨
  (∃ (a : Fin 4) (i : Idx), mark ms a i ∧ M = insert (low a) (block i)) ∨
  (∃ i, (∀ a : Fin 4, ¬mark ms a i) ∧ M = block i) ∨
  ∃ (a : Fin 5) (x : X), (∀ i, mark ms a i → outLabel x ∉ block i) ∧ M = {label a,outLabel x}

private theorem facts : decode 13 31 = fixed ∧
    (∀ (a : Fin 4) i, decode 13 (exterior (nth i)+2^a.val) = insert (low a) (block i)) ∧
    (∀ (a : Fin 5) (x : X), decode 13 (2^a.val+2^(5+x.val)) = {label a,outLabel x}) ∧
    (∀ (x : X) i, outLabel x ∈ block i ↔ (nth i).1 = x.val ∨ (nth i).2 = x.val) := by decide +kernel

private theorem index_mem (i : Idx) : (nth i,i.val) ∈ E.zipIdx :=
  List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem _)

private theorem unpack {t : (Nat × Nat) × Nat} (h : t ∈ E.zipIdx) : ∃ i : Idx, t = (nth i,i.val) := by
  obtain ⟨e,j⟩ := t
  obtain ⟨bound,equal⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp h)
  have size : E.length = 28 := by decide +kernel
  exact ⟨⟨j,size ▸ bound⟩,Prod.ext equal.symm rfl⟩

theorem mem_family (ms : List Nat) (M : Line) : M ∈ family ms ↔ generated ms M := by
  obtain ⟨base,three,two,hits⟩ := facts
  constructor
  · intro hm
    obtain ⟨n,raw,e⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    subst M
    change n ∈ lines ms at raw
    simp only [lines,List.mem_append,List.mem_singleton,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter] at raw
    rcases raw with (((rfl | ⟨a,ha,t,⟨ht,h⟩,rfl⟩) | ⟨t,⟨ht,h⟩,rfl⟩) | ⟨a,ha,x,⟨hx,h⟩,rfl⟩)
    · exact .inl base
    · obtain ⟨i,rfl⟩ := unpack ht
      exact .inr (.inl ⟨⟨a,ha⟩,i,h,three ⟨a,ha⟩ i⟩)
    · obtain ⟨i,rfl⟩ := unpack ht
      simp only [Bool.not_eq_true',List.any_eq_false] at h
      exact .inr (.inr (.inl ⟨i,fun a => h a.val (List.mem_range.mpr a.isLt),rfl⟩))
    · simp only [Bool.not_eq_true',List.any_eq_false] at h
      refine .inr (.inr (.inr ⟨⟨a,ha⟩,⟨x,hx⟩,?_,two ⟨a,ha⟩ ⟨x,hx⟩⟩))
      intro i m hit
      apply h _ (index_mem i)
      exact Bool.and_eq_true_iff.mpr ⟨m,by simpa only [Bool.or_eq_true,beq_iff_eq] using (hits ⟨x,hx⟩ i).mp hit⟩
  · intro hg
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    rcases hg with rfl | ⟨a,i,m,rfl⟩ | ⟨i,free,rfl⟩ | ⟨a,x,free,rfl⟩
    · exact ⟨31,by simp [lines],base⟩
    · refine ⟨_,List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)),three a i⟩
      exact List.mem_flatMap.mpr ⟨a.val,List.mem_range.mpr a.isLt,List.mem_map.mpr
        ⟨(nth i,i.val),List.mem_filter.mpr ⟨index_mem i,m⟩,rfl⟩⟩
    · refine ⟨_,List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
        ⟨(nth i,i.val),List.mem_filter.mpr ⟨index_mem i,?_⟩,rfl⟩)),rfl⟩
      simp only [Bool.not_eq_true',List.any_eq_false]
      exact fun a h => free ⟨a,List.mem_range.mp h⟩
    · refine ⟨_,List.mem_append_right _ (List.mem_flatMap.mpr ⟨a.val,List.mem_range.mpr a.isLt,
        List.mem_map.mpr ⟨x.val,List.mem_filter.mpr ⟨List.mem_range.mpr x.isLt,?_⟩,rfl⟩⟩),two a x⟩
      simp only [Bool.not_eq_true',List.any_eq_false]
      intro t ht bad
      obtain ⟨i,rfl⟩ := unpack ht
      obtain ⟨m,hit⟩ := Bool.and_eq_true_iff.mp bad
      exact free i m ((hits x i).mpr (by simpa only [Bool.or_eq_true,beq_iff_eq] using hit))

/-- A point permutation together with its induced exterior vertex and edge permutations. -/
structure Action where
  point : Equiv.Perm P
  vertex : Equiv.Perm X
  edge : Equiv.Perm Idx
  axis : fixed.map point.toEmbedding = fixed
  anchors : ∀ a : Fin 5, point (label a) = label a
  exteriorPt : ∀ x, point (outLabel x) = outLabel (vertex x)
  exteriorEdge : ∀ i, (block i).map point.toEmbedding = block (edge i)

theorem family_subset (A : Action) (src dst : List Nat)
    (marks : ∀ (a : Fin 5) i, mark src a i ↔ mark dst a (A.edge i)) :
    EFL13RankSixCatalogue.permFamily A.point (family src) ⊆ family dst := by
  intro M hm
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hm
  apply (mem_family dst _).mpr
  rcases (mem_family src B).mp hb with rfl | ⟨a,i,m,rfl⟩ | ⟨i,free,rfl⟩ | ⟨a,x,free,rfl⟩
  · exact .inl A.axis
  · have fix : A.point (low a) = low a := A.anchors ⟨a.val,by omega⟩
    exact .inr (.inl ⟨a,A.edge i,(marks ⟨a.val,by omega⟩ i).mp m,by simp [fix,A.exteriorEdge]⟩)
  · exact .inr (.inr (.inl ⟨A.edge i,fun a m => free a ((marks ⟨a.val,by omega⟩ i).mpr m),A.exteriorEdge i⟩))
  · refine .inr (.inr (.inr ⟨a,A.vertex x,?_,by simp [A.anchors,A.exteriorPt]⟩))
    intro j marked hit
    obtain ⟨i,rfl⟩ := A.edge.surjective j
    rw [← A.exteriorEdge,← A.exteriorPt] at hit
    obtain ⟨y,hy,eq⟩ := mem_map.mp hit
    exact free i ((marks a i).mpr marked) (A.point.injective eq ▸ hy)

theorem transfer (A : Action) (src dst : List Nat)
    (marks : ∀ (a : Fin 5) i, mark src a i ↔ mark dst a (A.edge i))
    (colour : EFL13Completion.Colorable (family dst)) : EFL13Completion.Colorable (family src) :=
  EFL13RankSixCatalogue.colorable_of_permFamily A.point
    (EFL13Completion.restrict (family_subset A src dst marks) colour)

def Action.reverse (A : Action) : Action where
  point := A.point.symm
  vertex := A.vertex.symm
  edge := A.edge.symm
  axis := by
    calc
      _ = (fixed.map A.point.toEmbedding).map A.point.symm.toEmbedding := congrArg _ A.axis.symm
      _ = _ := by simp [map_map]
  anchors a := A.point.symm_apply_eq.mpr (A.anchors a).symm
  exteriorPt x := A.point.symm_apply_eq.mpr (by simp [A.exteriorPt])
  exteriorEdge i := by
    conv_lhs => rw [← A.edge.apply_symm_apply i,← A.exteriorEdge]
    simp [map_map]

theorem family_size (A : Action) (src dst : List Nat)
    (marks : ∀ (a : Fin 5) i, mark src a i ↔ mark dst a (A.edge i)) :
    (family src).card = (family dst).card := by
  have bound (T : Action) (u v : List Nat)
      (m : ∀ (a : Fin 5) i, mark u a i ↔ mark v a (T.edge i)) :
      (family u).card ≤ (family v).card := by
    simpa only [EFL13RankSixCatalogue.permFamily,card_image_of_injective _ (map_injective _)]
      using card_le_card (family_subset T u v m)
  refine le_antisymm (bound A src dst marks) (bound A.reverse dst src ?_)
  intro a i
  simpa only [Action.reverse,Equiv.apply_symm_apply] using (marks a (A.edge.symm i)).symm

end EFLK8Transport
