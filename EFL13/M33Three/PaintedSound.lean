module
public import EFL13.M33Three.PaintedLeaf
public import EFL13.M33Three.PairFastLeaf
@[expose] public section

namespace EFL13M33Three
open EFLPaintedLeaf EFL13Geometry EFLFastCheck

private theorem colors_agree (g : List Nat) : ∀ a prev, classOK g a prev = chkClass g a prev := by
  induction g with
  | nil => intros; rfl
  | cons x xs ih =>
    intro used prev
    simp only [classOK,chkClass,ih]
    rfl

private theorem bits_agree (g : List Nat) : lineBits g = bits g := by
  induction g with
  | nil => rfl
  | cons x xs ih => simp only [lineBits,bits,ih]

private theorem painted_agree (gs : List (List Nat)) : paintedBits gs = coverAll gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [paintedBits,coverAll,bits_agree,ih]

theorem of_painted {S : Family} {ms : List Nat} {classes : List (List Nat)} {painted : Nat}
    (mask_eq : S.image EFLMask.mask = ms.toFinset)
    (ok : accepts ms classes painted = true) : CoreSol S := by
  apply pair_fast_leaf _ ms classes mask_eq
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨bound,proper⟩,eq⟩,fixed⟩,short⟩ := ok
  simp only [leafOK,Bool.and_eq_true]
  refine ⟨⟨bound,List.all_eq_true.mpr (fun g hg => ?_)⟩,List.all_eq_true.mpr (fun m hm => ?_)⟩
  · rw [← colors_agree]
    exact List.all_eq_true.mp proper g hg
  · rw [← painted_agree,eq]
    rcases List.mem_append.mp hm with h | h
    · exact List.all_eq_true.mp fixed m h
    · obtain ⟨hm,fit⟩ := List.mem_filter.mp h
      have test := List.all_eq_true.mp short m hm
      change (painted.testBit m || !(ms.all fun b => fkeep b m)) = true at test
      simpa only [fit,Bool.not_true,Bool.or_false] using test

end EFL13M33Three
