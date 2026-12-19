module
public import EFL13.Rank5Local.K8Normalize
public import EFL13.Rank5Local.K8Packing
@[expose] public section

namespace EFLK8Rows
open Finset LL EFLK8Star EFLMask
namespace Encode
abbrev E := EFLK8Packing.edges
open EFLK8Packing (exterior owned lines family)

namespace EflAux0357
theorem edgeCount : E.length = 28 := by decide +kernel
end EflAux0357
open EflAux0357 (edgeCount)
def nth (i : Fin 28) : Nat × Nat := E[i.val]'(edgeCount.symm ▸ i.isLt)
def block (i : Fin 28) : Line := decode 13 (exterior (nth i))
def label (a : Fin 5) : P := ⟨a.val,by omega⟩
def outLabel (x : Fin 8) : P := ⟨5+x.val,by omega⟩

private theorem fixedSet : fixed = univ.image label := by decide +kernel
private theorem outSet : univ \ fixed = univ.image outLabel := by decide +kernel
private theorem blocks : EFLK8Rows.edges fixed = univ.image block := by decide +kernel
private theorem base : decode 13 31 = fixed := by decide +kernel
private theorem three : ∀ (a : Fin 4) i,
    decode 13 (exterior (nth i) + 2^a.val) = insert (low a) (block i) := by decide +kernel
private theorem two : ∀ (a : Fin 5) (x : Fin 8),
    decode 13 (2^a.val + 2^(5+x.val)) = {label a,outLabel x} := by decide +kernel
private theorem hits : ∀ i (x : Fin 8), outLabel x ∈ block i ↔ (nth i).1 = x.val ∨ (nth i).2 = x.val := by decide +kernel

/-- Four masks with exactly the lexicographic K₈ edge indexing used by the generator. -/
def pack (F : Finset Line) : List Nat := List.ofFn (fun a : Fin 4 =>
  mask (univ.filter (fun i : Fin 28 => block i ∈ row F fixed (low a))))

private theorem own (F : Finset Line) (a : Fin 4) (i : Fin 28) :
    owned (pack F) a.val i.val = true ↔ block i ∈ row F fixed (low a) := by
  simp only [owned,pack,List.getElem?_ofFn,Fin.is_lt,↓reduceDIte,Option.getD_some,testBit_mask,
    mem_map,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨j,hj,h⟩
    exact (Fin.ext h : j = i) ▸ hj
  · intro h
    exact ⟨i,h,rfl⟩

private theorem own4 (F : Finset Line) (i : Nat) : owned (pack F) 4 i = false := by
  simp [owned,pack]

private theorem at_index (i : Fin 28) : (nth i,i.val) ∈ E.zipIdx := by
  apply List.mk_mem_zipIdx_iff_getElem?.mpr
  exact List.getElem?_eq_getElem _

private theorem origin {t : (Nat × Nat) × Nat} (h : t ∈ E.zipIdx) :
    ∃ i : Fin 28, t = (nth i,i.val) := by
  obtain ⟨e,j⟩ := t
  have hj := List.mk_mem_zipIdx_iff_getElem?.mp h
  obtain ⟨bound,equal⟩ := List.getElem?_eq_some_iff.mp hj
  exact ⟨⟨j,edgeCount ▸ bound⟩,Prod.ext equal.symm rfl⟩

private theorem member {ms : List Nat} {n : Nat} (hm : n ∈ lines ms) : decode 13 n ∈ family ms :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨n,hm,rfl⟩)

private theorem liftMem (F : Finset Line) (a : Fin 4) (i : Fin 28)
    (br : block i ∈ row F fixed (low a)) : insert (low a) (block i) ∈ family (pack F) := by
  rw [← three]
  apply member
  unfold lines
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨a.val,List.mem_range.mpr a.isLt,
    List.mem_map.mpr ⟨(nth i,i.val),List.mem_filter.mpr ⟨at_index i,(own F a i).mpr br⟩,rfl⟩⟩

private theorem outMem (F : Finset Line) (i : Fin 28)
    (free : ∀ a ∈ fixed, block i ∉ row F fixed a) : block i ∈ family (pack F) := by
  apply member
  unfold lines
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_map.mpr
  refine ⟨(nth i,i.val),List.mem_filter.mpr ⟨at_index i,?_⟩,rfl⟩
  simp only [Bool.not_eq_true',List.any_eq_false]
  intro a ha
  have aa : a < 4 := List.mem_range.mp ha
  have al : low ⟨a,aa⟩ ∈ fixed := mem_insert_of_mem (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
  exact fun h => free _ al ((own F ⟨a,aa⟩ i).mp h)

private theorem crossMem (F : Finset Line) (a : Fin 5) (x : Fin 8)
    (free : ∀ B ∈ row F fixed (label a), outLabel x ∉ B) :
    ({label a,outLabel x} : Line) ∈ family (pack F) := by
  rw [← two]
  apply member
  unfold lines
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨a.val,List.mem_range.mpr a.isLt,List.mem_map.mpr ⟨x.val,List.mem_filter.mpr
    ⟨List.mem_range.mpr x.isLt,?_⟩,rfl⟩⟩
  simp only [Bool.not_eq_true',List.any_eq_false]
  intro t ht
  obtain ⟨i,rfl⟩ := origin ht
  intro h
  obtain ⟨o,xy⟩ := Bool.and_eq_true_iff.mp h
  by_cases small : a.val < 4
  · have marked := (own F ⟨a.val,small⟩ i).mp o
    apply free _ marked
    exact (hits i x).mpr (by simpa only [Bool.or_eq_true,beq_iff_eq] using xy)
  · have last : a.val = 4 := by omega
    rw [last,own4] at o
    contradiction

theorem included (g : Space F) (hl : fixed ∈ F) (pairs : pairSystem F fixed)
    (unused : row F fixed 4 = ∅) : F ⊆ family (pack F) := by
  intro M hm
  rcases (reconstruct g hl pairs).mp hm with rfl | ⟨a,al,B,br,rfl⟩ | ⟨be,free⟩ | ⟨a,al,x,xl,rfl,free⟩
  · exact base ▸ member (ms := pack F) (by simp [lines])
  · rcases mem_insert.mp al with rfl | ha
    · simp [unused] at br
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp (blocks ▸ (mem_filter.mp br).1)
    exact liftMem F j i br
  · obtain ⟨i,_,rfl⟩ := mem_image.mp (blocks ▸ be)
    exact outMem F i free
  · obtain ⟨j,_,rfl⟩ := mem_image.mp (fixedSet ▸ al)
    obtain ⟨k,_,rfl⟩ := mem_image.mp (outSet ▸ mem_sdiff.mpr ⟨mem_univ _,xl⟩)
    exact crossMem F j k free

private theorem inBlock (i : Fin 28) : block i ∈ EFLK8Rows.edges fixed :=
  blocks.symm ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩

private theorem indexOf {B : Line} (hb : B ∈ EFLK8Rows.edges fixed) : ∃ i : Fin 28, block i = B := by
  obtain ⟨i,_,e⟩ := mem_image.mp (blocks ▸ hb)
  exact ⟨i,e⟩

theorem packed_eq (g : Space F) (hl : fixed ∈ F) (pairs : pairSystem F fixed)
    (unused : row F fixed 4 = ∅) : family (pack F) = F := by
  apply Subset.antisymm _ (included g hl pairs unused)
  intro M hm
  change M ∈ ((lines (pack F)).map (decode 13)).toFinset at hm
  obtain ⟨m,raw,heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  subst M
  change m ∈ lines (pack F) at raw
  simp only [lines,List.mem_append,List.mem_singleton,List.mem_flatMap,List.mem_range,
    List.mem_map,List.mem_filter] at raw
  apply (reconstruct g hl pairs).mpr
  rcases raw with (((rfl | ⟨a,ha,t,⟨ht,allowed⟩,rfl⟩) | ⟨t,⟨ht,free⟩,rfl⟩) |
    ⟨a,ha,x,⟨hx,free⟩,rfl⟩)
  · exact .inl base
  · obtain ⟨i,rfl⟩ := origin ht
    let j : Fin 4 := ⟨a,ha⟩
    exact .inr (.inl ⟨low j,mem_insert_of_mem (mem_image.mpr ⟨j,mem_univ _,rfl⟩),
      block i,(own F j i).mp allowed,three j i⟩)
  · obtain ⟨i,rfl⟩ := origin ht
    have absent : ∀ a ∈ fixed, block i ∉ row F fixed a := by
      intro a ah br
      rcases mem_insert.mp ah with rfl | ah
      · simp [unused] at br
      obtain ⟨j,_,rfl⟩ := mem_image.mp ah
      simp only [Bool.not_eq_true',List.any_eq_false] at free
      exact free j.val (List.mem_range.mpr j.isLt) ((own F j i).mpr br)
    exact .inr (.inr (.inl ⟨inBlock i,absent⟩))
  · let j : Fin 5 := ⟨a,ha⟩
    let k : Fin 8 := ⟨x,hx⟩
    have al : label j ∈ fixed := fixedSet.symm ▸ mem_image.mpr ⟨j,mem_univ _,rfl⟩
    have xl : outLabel k ∉ fixed := (mem_sdiff.mp (outSet.symm ▸ mem_image.mpr ⟨k,mem_univ _,rfl⟩)).2
    refine .inr (.inr (.inr ⟨label j,al,outLabel k,xl,two j k,?_⟩))
    intro B br xb
    obtain ⟨i,rfl⟩ := indexOf (mem_filter.mp br).1
    by_cases small : a < 4
    · have bit := (own F ⟨a,small⟩ i).mpr br
      have touch := (hits i k).mp xb
      simp only [Bool.not_eq_true',List.any_eq_false] at free
      apply free _ (at_index i)
      exact Bool.and_eq_true_iff.mpr ⟨bit,by simpa only [Bool.or_eq_true,beq_iff_eq] using touch⟩
    · have last : label j = 4 := Fin.ext (by change a = 4; omega)
      simp [last,unused] at br

end Encode
end EFLK8Rows
