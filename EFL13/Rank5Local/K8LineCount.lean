module
public import EFL13.Rank5Local.K8Node
@[expose] public section

namespace EFLK8LineCount
open Finset LL EFLK8Rows EFLK8Rows.Encode EFLK8Rows.Matchings EFLK8Transport EFLK8Packing EFLMask

def holes (B : Matching) : Finset X := univ.filter (fun x => ∀ i ∈ B, outLabel x ∉ block i)
def ends (i : Idx) : Finset X := univ.filter (fun x => outLabel x ∈ block i)
private theorem twoEnds : ∀ i, (ends i).card = 2 := by decide +kernel

theorem holes_card (ok : Admissible ms) (a : Fin 4) :
    (holes (bits ms a)).card + 2*(bits ms a).card = 8 := by
  let B := bits ms a
  have dis : (B : Set Idx).PairwiseDisjoint ends := by
    intro i hi j hj ne
    exact disjoint_left.mpr (fun x ix jx => disjoint_left.mp (ok.matching a i hi j hj ne)
      (mem_filter.mp ix).2 (mem_filter.mp jx).2)
  have hc : holes B = univ \ B.biUnion ends := by
    ext x
    simp [holes,ends]
  have full := card_sdiff_add_card_eq_card (s := B.biUnion ends) (t := univ) (subset_univ _)
  rw [← hc,card_biUnion dis] at full
  simpa [B,twoEnds,Nat.mul_comm] using full

private theorem mark_iff (a : Fin 4) (i : Idx) : mark ms a i ↔ i ∈ bits ms a := by
  simp [mark,owned,bits,decode]

/-- At most one anchored or unanchored line is carried by each of the 28 exterior pairs. -/
noncomputable def liftEdge (ms : List Nat) (i : Idx) : Line := by
  classical
  exact if h : ∃ a : Fin 4, mark ms a i then insert (low h.choose) (block i) else block i

private theorem fixedLift (ok : Admissible ms) {a : Fin 4} (m : mark ms a i) :
    liftEdge ms i = insert (low a) (block i) := by
  have h : ∃ a : Fin 4, mark ms a i := ⟨a,m⟩
  have eq : h.choose = a := by
    by_contra ne
    exact disjoint_left.mp (ok.separate _ _ ne) ((mark_iff _ _).mp h.choose_spec) ((mark_iff _ _).mp m)
  simp [liftEdge,h,eq]

def crosses (ms : List Nat) (a : Fin 4) : Finset Line :=
  (holes (bits ms a)).image (fun x => {low a,outLabel x})

theorem upper (ok : Admissible ms) : (family ms).card + 2*(∑ a : Fin 4, (bits ms a).card) ≤ 69 := by
  classical
  let base : Finset Line := univ.image (liftEdge ms)
  let extra : Finset Line := (univ : Finset X).image (fun x => {(4:P),outLabel x})
  let rows := univ.biUnion (crosses ms)
  have incl : family ms ⊆ insert fixed (base ∪ (extra ∪ rows)) := by
    intro M hm
    rcases (mem_family ms M).mp hm with rfl | ⟨a,i,m,rfl⟩ | ⟨i,free,rfl⟩ | ⟨a,x,missing,rfl⟩
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,fixedLift ok m⟩))
    · have h : ¬∃ a : Fin 4, mark ms a i := by simpa using free
      exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,by simp [liftEdge,h]⟩))
    · apply mem_insert_of_mem ∘ mem_union_right _
      by_cases lt : a.val < 4
      · let b : Fin 4 := ⟨a.val,lt⟩
        apply mem_union_right _ (mem_biUnion.mpr ⟨b,mem_univ _,?_⟩)
        apply mem_image.mpr
        exact ⟨x,mem_filter.mpr ⟨mem_univ _,fun j hj => missing j ((mark_iff b j).mpr hj)⟩,rfl⟩
      · have eq : label a = 4 := Fin.ext (by change a.val = 4; omega)
        exact mem_union_left _ (mem_image.mpr ⟨x,mem_univ _,by rw [eq]⟩)
  have b : base.card ≤ 28 := by simpa [base] using (card_image_le (s := (univ : Finset Idx)) (f := liftEdge ms))
  have e : extra.card ≤ 8 := by simpa [extra] using (card_image_le (s := (univ : Finset X)) (f := fun x => ({(4:P),outLabel x}:Line)))
  have rowsLe : rows.card ≤ ∑ a : Fin 4, (holes (bits ms a)).card :=
    (card_biUnion_le).trans (sum_le_sum (fun _ _ => card_image_le))
  have total := sum_congr (s₁ := (univ : Finset (Fin 4))) rfl (fun a _ => holes_card ok a)
  rw [sum_add_distrib,← mul_sum] at total
  have forty : (∑ _ : Fin 4, (8:Nat)) = 32 := by decide
  rw [forty] at total
  have c := card_le_card incl
  have i := card_insert_le fixed (base ∪ (extra ∪ rows))
  have u := card_union_le base (extra ∪ rows)
  have v := card_union_le extra rows
  omega

end EFLK8LineCount
