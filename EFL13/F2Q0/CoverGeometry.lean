module
public import EFL13.TwoFivesOneQuad.Normal
public import EFL13.Decode
public import EFL13.PairCompletion
@[expose] public section

namespace EFLF2Q0
open Finset EFL13Geometry

def firstFive : EFL13Geometry.Line := {0,1,2,3,4}
def secondFive (apart : Bool) : EFL13Geometry.Line :=
  if apart then {5,6,7,8,9} else {0,5,6,7,8}

def firstMask : Nat := 31
def secondMask (apart : Bool) : Nat := if apart then 992 else 481

private def reorderAnchor (apart : Bool) : Equiv.Perm (Fin 13) :=
  if apart then Equiv.refl _ else Equiv.swap 0 4

private theorem reorder_first : ∀ apart : Bool,
    EFLTwoFivesOneQuad.anchorA.image (reorderAnchor apart) = firstFive := by decide +kernel

private theorem reorder_second : ∀ apart : Bool,
    (EFLTwoFivesOneQuad.anchorB apart).image (reorderAnchor apart) = secondFive apart := by decide +kernel

/-- The mask predicate constructed from a geometrically relabeled family. -/
def masked (Q : Family) (e : Equiv.Perm (Fin 13)) (a : Nat) : Prop :=
  ∃ L ∈ Q, EFLMask.mask (L.map e.toEmbedding) = a

def normalized (Q : Family) (apart : Bool) (e : Equiv.Perm (Fin 13)) : Prop :=
  (Q.filter (·.card = 5)).image (fun L => L.image e) = {firstFive,secondFive apart}

theorem normalize_F2Q0 {Q : Family} (lin : Linear Q) (fives : count Q 5 = 2) :
    ∃ apart e, normalized Q apart e := by
  obtain ⟨apart,e,fs⟩ := EFLTwoFivesOneQuad.normalize_fives lin fives
  refine ⟨apart,e.trans (reorderAnchor apart),?_⟩
  have eq (L : EFL13Geometry.Line) :
      L.image (e.trans (reorderAnchor apart)) = (L.image e).image (reorderAnchor apart) := by
    rw [image_image]
    rfl
  change (Q.filter _).image (fun L => L.image (e.trans (reorderAnchor apart))) = _
  simp only [eq]
  change (Q.filter _).image ((fun L : EFL13Geometry.Line => L.image (reorderAnchor apart)) ∘
    (fun L : EFL13Geometry.Line => L.image e)) = _
  rw [← image_image,fs,image_insert,image_singleton,reorder_first,reorder_second]

private theorem mapped_overlap (e : Equiv.Perm (Fin 13)) (A B : EFL13Geometry.Line) :
    EFLTree.overlap 13 (EFLMask.mask (A.map e.toEmbedding)) (EFLMask.mask (B.map e.toEmbedding)) =
      (A ∩ B).card := by
  rw [EFLMask.overlap_mask,← map_inter,card_map]

private theorem mask_inj (e : Equiv.Perm (Fin 13)) :
    Function.Injective (fun L : EFL13Geometry.Line => EFLMask.mask (L.map e.toEmbedding)) :=
  EFLMask.mask_injective.comp (map_injective _)

theorem masked_linear {Q : Family} (lin : Linear Q) (e : Equiv.Perm (Fin 13)) :
    EFLTree.Linear 13 (masked Q e) := by
  rintro a b ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩ ne
  rw [mapped_overlap]
  exact lin A hA B hB (fun h => ne (congrArg (fun L : EFL13Geometry.Line => EFLMask.mask (L.map e.toEmbedding)) h))

theorem color_of_masked {Q : Family} (e : Equiv.Perm (Fin 13))
    (h : EFLTree.Colourable 13 13 (masked Q e)) : EFL13Completion.Colorable Q := by
  obtain ⟨c,proper⟩ := h
  refine ⟨fun L => c (EFLMask.mask (L.val.map e.toEmbedding)),?_⟩
  rintro L M ne ⟨x,xl,xm⟩
  exact proper _ _ ⟨L.val,L.property,rfl⟩ ⟨M.val,M.property,rfl⟩
    (fun eq => ne (Subtype.ext (mask_inj e eq)))
    (by rw [mapped_overlap]; exact card_pos.mpr ⟨x,mem_inter.mpr ⟨xl,xm⟩⟩)

def BaseDomain (apart : Bool) (a : Nat) : Prop :=
  a = firstMask ∨ a = secondMask apart ∨
    (a < 8192 ∧ (EFLTree.overlap 13 a a = 2 ∨ EFLTree.overlap 13 a a = 3) ∧
      EFLTree.overlap 13 a firstMask ≤ 1 ∧ EFLTree.overlap 13 a (secondMask apart) ≤ 1)

private theorem mask_first : EFLMask.mask firstFive = firstMask := by decide +kernel
private theorem mask_second : ∀ apart : Bool, EFLMask.mask (secondFive apart) = secondMask apart := by
  decide +kernel

theorem normalized_base {Q : Family} {apart : Bool} {e : Equiv.Perm (Fin 13)}
    (norm : normalized Q apart e) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : Linear Q) (cap : ∀ L ∈ Q, L.card ≤ 5) (noQuads : count Q 4 = 0) :
    ∀ a, masked Q e a → BaseDomain apart a := by
  have first : firstFive ∈ {firstFive,secondFive apart} := mem_insert_self _ _
  have second : secondFive apart ∈ ({firstFive,secondFive apart} : Family) :=
    mem_insert_of_mem (mem_singleton_self _)
  change (Q.filter (·.card = 5)).image (fun (L : EFL13Geometry.Line) => L.image e) = _ at norm
  obtain ⟨A,a,ea⟩ := mem_image.mp (norm.symm ▸ first)
  obtain ⟨B,b,eb⟩ := mem_image.mp (norm.symm ▸ second)
  have aq := (mem_filter.mp a).1
  have bq := (mem_filter.mp b).1
  have mapA : A.map e.toEmbedding = firstFive := by
    rw [map_eq_image]
    exact ea
  have mapB : B.map e.toEmbedding = secondFive apart := by
    rw [map_eq_image]
    exact eb
  have ma : EFLMask.mask (A.map e.toEmbedding) = firstMask := by rw [mapA,mask_first]
  have mb : EFLMask.mask (B.map e.toEmbedding) = secondMask apart := by rw [mapB,mask_second]
  rintro _ ⟨L,l,rfl⟩
  by_cases f : L.card = 5
  · have m : L.image e ∈ ({firstFive,secondFive apart} : Family) := norm ▸
      mem_image.mpr ⟨L,mem_filter.mpr ⟨l,f⟩,rfl⟩
    rcases mem_insert.mp m with h | h
    · exact Or.inl (by rw [map_eq_image]; change EFLMask.mask (L.image e) = firstMask; rw [h,mask_first])
    · have h' := mem_singleton.mp h
      exact Or.inr (Or.inl (by rw [map_eq_image]; change EFLMask.mask (L.image e) = secondMask apart; rw [h',mask_second]))
  have noFour : L.card ≠ 4 := by
    intro four
    have pos : 0 < count Q 4 := card_pos.mpr ⟨L,mem_filter.mpr ⟨l,four⟩⟩
    omega
  have la : L ≠ A := fun e => f (e ▸ (mem_filter.mp a).2)
  have lb : L ≠ B := fun e => f (e ▸ (mem_filter.mp b).2)
  have rank : L.card = 2 ∨ L.card = 3 := by have x := size L l; have y := cap L l; omega
  refine Or.inr (Or.inr ⟨EFLMask.mask_lt _,?_,?_,?_⟩)
  · rwa [mapped_overlap,inter_self]
  · rw [← ma,mapped_overlap]
    exact lin L l A aq la
  · rw [← mb,mapped_overlap]
    exact lin L l B bq lb

end EFLF2Q0
