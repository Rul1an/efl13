module
public import EFL13.M33Three.QuadSixABLabels
@[expose] public section

namespace EFL13M33Three.SixCycles.WordOrder
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Finset

def digit (k : Fin 6) (i : Fin 3) : Fin 3 :=
  ([[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] : List (List (Fin 3)))[k.val]![i.val]!

private theorem sort_three (v : Fin 3 → Nat) : ∃ k : Fin 6,
    v (digit k 0) ≤ v (digit k 1) ∧ v (digit k 1) ≤ v (digit k 2) := by
  have cmp : (v 0 ≤ v 1 ∧ v 1 ≤ v 2) ∨ (v 0 ≤ v 2 ∧ v 2 ≤ v 1) ∨ (v 1 ≤ v 0 ∧ v 0 ≤ v 2) ∨ (v 1 ≤ v 2 ∧ v 2 ≤ v 0) ∨ (v 2 ≤ v 0 ∧ v 0 ≤ v 1) ∨ (v 2 ≤ v 1 ∧ v 1 ≤ v 0) := by omega
  rcases cmp with h | h | h | h | h | h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩
  · exact ⟨4,h⟩
  · exact ⟨5,h⟩
def back (l r : Fin 6) (x : Fin 13) : Fin 13 :=
  if a : x.val < 3 then ⟨(digit l ⟨x.val,a⟩).val,by have := (digit l ⟨x.val,a⟩).isLt; omega⟩
  else if b : 4 ≤ x.val ∧ x.val < 7 then
    let j : Fin 3 := ⟨x.val-4,by omega⟩
    ⟨4+(digit r j).val,by have := (digit r j).isLt; omega⟩
  else x
namespace EflAux0006
theorem inj : ∀ l r x y, back l r x = back l r y → x = y := by decide +kernel
end EflAux0006
open EflAux0006 (inj)
noncomputable def anchorPerm (l r : Fin 6) : Equiv.Perm (Fin 13) :=
  (Equiv.ofBijective (back l r) ⟨inj l r,Finite.surjective_of_injective (inj l r)⟩).symm

def ordered (w : List (Fin 13)) : Prop := w.idxOf 0 ≤ w.idxOf 1 ∧ w.idxOf 1 ≤ w.idxOf 2 ∧
  w.idxOf 4 ≤ w.idxOf 5 ∧ w.idxOf 5 ≤ w.idxOf 6

private theorem index_map (w : List (Fin 13)) (e : Equiv.Perm (Fin 13)) (x : Fin 13) :
    (w.map e).idxOf (e x) = w.idxOf x := by
  induction w with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : y = x
    · subst y; simp
    · have diff : e y ≠ e x := fun eq => h (e.injective eq)
      simp [h,diff,ih]

private theorem left_val : ∀ l r (i : Fin 3), back l r ⟨i.val,by omega⟩ =
    ⟨(digit l i).val,by have := (digit l i).isLt; omega⟩ := by decide +kernel
private theorem right_val : ∀ l r (i : Fin 3), back l r ⟨4+i.val,by omega⟩ =
    ⟨4+(digit r i).val,by have := (digit r i).isLt; omega⟩ := by decide +kernel

/-- Order each side of the two quads by the first appearance of the anchor.
The same point permutation acts on all cell and cycle labels. -/
theorem normalize (w : List (Fin 13)) :
    ∃ l r, ordered (w.map (anchorPerm l r)) := by
  let L (i : Fin 3) : Fin 13 := ⟨i.val,by omega⟩
  let R (i : Fin 3) : Fin 13 := ⟨4+i.val,by omega⟩
  obtain ⟨l,hl⟩ := sort_three (fun i => w.idxOf (L i))
  obtain ⟨r,hr⟩ := sort_three (fun i => w.idxOf (R i))
  refine ⟨l,r,?_⟩
  have idx (x : Fin 13) : (w.map (anchorPerm l r)).idxOf x = w.idxOf (back l r x) := by
    have eq := index_map w (anchorPerm l r) ((anchorPerm l r).symm x)
    rw [Equiv.apply_symm_apply] at eq
    exact eq
  have left (i) : (w.map (anchorPerm l r)).idxOf (L i) = w.idxOf (L (digit l i)) :=
    (idx _).trans (congrArg w.idxOf (left_val l r i))
  have right (i) : (w.map (anchorPerm l r)).idxOf (R i) = w.idxOf (R (digit r i)) :=
    (idx _).trans (congrArg w.idxOf (right_val l r i))
  change (w.map _).idxOf (L 0) ≤ (w.map _).idxOf (L 1) ∧ (w.map _).idxOf (L 1) ≤ (w.map _).idxOf (L 2) ∧
    (w.map _).idxOf (R 0) ≤ (w.map _).idxOf (R 1) ∧ (w.map _).idxOf (R 1) ≤ (w.map _).idxOf (R 2)
  simpa only [left,right] using And.intro hl.1 (And.intro hl.2 hr)

theorem fixes_outside (l r : Fin 6) (p : Fin 13) (out : 7 ≤ p.val) :
    anchorPerm l r p = p := by
  apply (anchorPerm l r).symm.injective
  change _ = back l r p
  rw [Equiv.symm_apply_apply]
  simp [back,show ¬ p.val < 3 by omega,show ¬ (4 ≤ p.val ∧ p.val < 7) by omega]
end EFL13M33Three.SixCycles.WordOrder
