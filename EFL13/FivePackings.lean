module
public import EFL13.FiveCells
@[expose] public section

namespace EFL68
open Finset

/-- All subsets of the candidate list whose distinct members have compatible masks. -/
def packings : List Mask → List (List Mask)
  | [] => [[]]
  | m :: rest =>
    let tail := packings rest
    tail ++ (tail.filter fun row => row.all (compatible m)).map (m :: ·)

def sharedMasks : List Mask := (List.finRange 32).filter shared

theorem mem_packings {s : Finset Mask} (candidates : List Mask)
    (sub : s ⊆ candidates.toFinset)
    (ok : ∀ m ∈ s, ∀ n ∈ s, m ≠ n → compatible m n = true) :
    ∃ row ∈ packings candidates, row.toFinset = s := by
  induction candidates generalizing s with
  | nil =>
    have e : s = ∅ := by simpa using sub
    exact ⟨[], by simp [packings], by simp [e]⟩
  | cons m rest ih =>
    by_cases hm : m ∈ s
    · have hsub : s.erase m ⊆ rest.toFinset := by
        intro n hn
        have both := mem_erase.mp hn
        have h := List.mem_toFinset.mp (sub both.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp h).resolve_left both.1)
      obtain ⟨row,hr,eq⟩ := ih hsub (fun _ hx _ hy => ok _ (mem_of_mem_erase hx) _ (mem_of_mem_erase hy))
      have all : row.all (compatible m) = true := by
        apply List.all_eq_true.mpr
        intro n hn
        have see : n ∈ s.erase m := eq ▸ List.mem_toFinset.mpr hn
        exact ok m hm n (mem_of_mem_erase see) (mem_erase.mp see).1.symm
      refine ⟨m :: row, List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row, ?_, rfl⟩)), ?_⟩
      · exact List.mem_filter.mpr ⟨hr,all⟩
      · rw [List.toFinset_cons,eq,insert_erase hm]
    · have hsub : s ⊆ rest.toFinset := by
        intro n hn
        have h := List.mem_toFinset.mp (sub hn)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp h).resolve_left (fun eq => hm (eq ▸ hn)))
      obtain ⟨row,hr,eq⟩ := ih hsub ok
      exact ⟨row,List.mem_append.mpr (Or.inl hr),eq⟩

private theorem shared_mass {A : Anchors} (ln : LinearAnchors A) {m : Mask}
    (hm : m ∈ sharedSet A) : signature A m = 1 := by
  obtain ⟨hs,hp⟩ := (mem_filter.mp hm).2
  have high := shared_count_le ln hs
  omega

private theorem weighted_total (A : Anchors) :
    (∑ m : Mask, weight m * signature A m) = ∑ j : Anchor, (A j).card := by
  calc
    _ = ∑ m : Mask, ∑ j ∈ univ.filter (fun j => bit m j), signature A m := by
      simp only [sum_const, Nat.nsmul_eq_mul, card_weight]
    _ = ∑ m : Mask, ∑ j : Anchor, if bit m j then signature A m else 0 := by
      simp only [sum_filter]
    _ = _ := by rw [sum_comm]; simp only [← sum_filter,card_line]

private theorem budget (A : Anchors) (ln : LinearAnchors A) (size : ∀ j, (A j).card = 3) :
    2 ≤ ∑ m ∈ sharedSet A, (weight m - 1) := by
  have weighted := weighted_total A
  simp [size] at weighted
  have cells := total A
  have bound : (∑ m : Mask, weight m * signature A m) ≤
      ∑ m : Mask, ((weight m - 1) * signature A m + signature A m) := by
    apply sum_le_sum
    intro m _
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [sum_add_distrib] at bound
  have support : (∑ m : Mask, (weight m - 1) * signature A m) =
      ∑ m ∈ sharedSet A, (weight m - 1) := by
    symm
    rw [sharedSet,sum_filter]
    apply sum_congr rfl
    intro m _
    by_cases w : 2 ≤ weight m
    · by_cases s : 0 < signature A m
      · have al : m ∈ sharedSet A := by simp [sharedSet,shared,w,s]
        simp [shared,w,shared_mass ln al]
      · simp [shared,w,show signature A m = 0 by omega]
    · simp [shared,w,show weight m - 1 = 0 by omega]
  omega

private theorem degree (A : Anchors) (ln : LinearAnchors A) (j : Anchor) (h : (A j).card = 3) :
    ((sharedSet A).filter (fun m => bit m j)).card ≤ 3 := by
  let T := (sharedSet A).filter (fun m => bit m j)
  calc
    T.card = ∑ m ∈ T, signature A m := by
      symm
      calc
        _ = ∑ m ∈ T, (1 : ℕ) :=
          sum_congr rfl (fun _ hm => shared_mass ln (mem_filter.mp hm).1)
        _ = _ := by simp
    _ ≤ ∑ m ∈ univ.filter (fun m => bit m j), signature A m :=
      sum_le_sum_of_subset_of_nonneg (fun _ hm => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hm).2⟩)
        (by intros; omega)
    _ = 3 := (card_line A j).trans h

def feasible (row : List Mask) : Prop :=
  (∀ j : Anchor, (row.toFinset.filter (fun m => bit m j)).card ≤ 3) ∧
  2 ≤ ∑ m ∈ row.toFinset, (weight m - 1)

instance (row : List Mask) : Decidable (feasible row) := by
  unfold feasible
  infer_instance

def headMasks : List Mask := sharedMasks.filter (fun m => m.val < 11)

def tailMasks : List Mask := sharedMasks.filter (fun m => 11 ≤ m.val)

def patternsFor (head : List Mask) : List (List Mask) :=
  ((packings (tailMasks.filter fun n => head.all (fun m => compatible m n))).map (head ++ ·)).filter
    (fun row => decide (feasible row))

def patterns : List (List Mask) := (packings headMasks).flatMap patternsFor

theorem sharedSet_in_patterns (A : Anchors) (ln : LinearAnchors A) (size : ∀ j, (A j).card = 3) :
    ∃ row ∈ patterns, row.toFinset = sharedSet A := by
  let left := (sharedSet A).filter (fun m => m.val < 11)
  let right := (sharedSet A).filter (fun m => 11 ≤ m.val)
  have inHead : left ⊆ headMasks.toFinset := by
    intro m hm
    obtain ⟨hl,small⟩ := mem_filter.mp hm
    have sh := (mem_filter.mp hl).2.1
    simp [headMasks,sharedMasks,small,sh]
  obtain ⟨head,hp,ep⟩ := mem_packings headMasks inHead
    (fun _ hm _ hn ne => sharedSet_compatible ln (mem_filter.mp hm).1 (mem_filter.mp hn).1 ne)
  have inTail : right ⊆ (tailMasks.filter fun n => head.all (fun m => compatible m n)).toFinset := by
    intro n hn
    obtain ⟨hr,large⟩ := mem_filter.mp hn
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨by simp [tailMasks,sharedMasks,large,(mem_filter.mp hr).2.1],List.all_eq_true.mpr ?_⟩
    intro m hm
    have selected : m ∈ left := ep ▸ List.mem_toFinset.mpr hm
    obtain ⟨hl,small⟩ := mem_filter.mp selected
    exact sharedSet_compatible ln hl hr (fun e => by rw [e] at small; omega)
  obtain ⟨suffix,hs,es⟩ := mem_packings _ inTail
    (fun _ hm _ hn ne => sharedSet_compatible ln (mem_filter.mp hm).1 (mem_filter.mp hn).1 ne)
  have eq : (head ++ suffix).toFinset = sharedSet A := by
    rw [List.toFinset_append,ep,es]
    ext m
    simp only [left,right,mem_union,mem_filter]
    constructor
    · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
    · intro h
      by_cases small : m.val < 11
      · exact Or.inl ⟨h,small⟩
      · exact Or.inr ⟨h,by omega⟩
  have f : feasible (head ++ suffix) := by
    unfold feasible
    rw [eq]
    exact ⟨fun j => degree A ln j (size j),budget A ln size⟩
  refine ⟨head ++ suffix,List.mem_flatMap.mpr ⟨head,hp,?_⟩,eq⟩
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨suffix,hs,rfl⟩,decide_eq_true f⟩

end EFL68
