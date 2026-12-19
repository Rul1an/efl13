module
public import EFL13.M33Three.QuadNinePick
@[expose] public section

namespace EFLSlots
open Finset EFLOuter

/-- Enumerate disjoint sublists of length k, in the order of the input. -/
def «matches» : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs =>
    ((«matches» k xs).filter (fun t => t.all (fun n => x &&& n == 0))).map (x :: ·) ++
      «matches» (k + 1) xs
termination_by structural _ avail => avail

theorem matchesCover {k : ℕ} {avail : List ℕ} {R : Finset LL.Line}
    (size : R.card = k) (sub : ∀ A ∈ R, mask A ∈ avail)
    (dis : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → Disjoint A B) :
    ∃ t ∈ «matches» k avail, ∀ n : ℕ, n ∈ t ↔ ∃ A ∈ R, mask A = n := by
  induction avail generalizing k R with
  | nil =>
    have e : R = ∅ := by
      apply eq_empty_of_forall_notMem
      intro A h
      exact List.not_mem_nil (sub A h)
    subst R
    subst k
    exact ⟨[], by simp [«matches»], by simp⟩
  | cons x xs ih =>
    cases k with
    | zero =>
      have e := card_eq_zero.mp size
      subst R
      exact ⟨[], by simp [«matches»], by simp⟩
    | succ k =>
      rw [«matches»]
      by_cases hit : ∃ A ∈ R, mask A = x
      · obtain ⟨A,hA,rfl⟩ := hit
        have s : (R.erase A).card = k := by rw [card_erase_of_mem hA,size,Nat.add_sub_cancel]
        have inside (B) (hB : B ∈ R.erase A) : mask B ∈ xs := by
          obtain ⟨ne,m⟩ := mem_erase.mp hB
          exact (List.mem_cons.mp (sub B m)).resolve_left (fun eq => ne (mask_injective eq))
        obtain ⟨t,mt,rep⟩ := ih s inside (fun B m C n => dis B (mem_of_mem_erase m) C (mem_of_mem_erase n))
        refine ⟨mask A :: t, List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨t,?_,rfl⟩)),?_⟩
        · refine List.mem_filter.mpr ⟨mt,List.all_eq_true.mpr ?_⟩
          intro n hn
          obtain ⟨B,hB,rfl⟩ := (rep n).mp hn
          obtain ⟨ne,m⟩ := mem_erase.mp hB
          exact beq_iff_eq.mpr (EFL13M33Three.QuadNine.mask_disjoint (dis A hA B m ne.symm))
        · intro n
          rw [List.mem_cons,rep]
          constructor
          · rintro (eq|⟨B,hB,eq⟩)
            · exact ⟨A,hA,eq.symm⟩
            · exact ⟨B,mem_of_mem_erase hB,eq⟩
          · rintro ⟨B,hB,rfl⟩
            by_cases eq : B = A
            · exact Or.inl (congrArg mask eq)
            · exact Or.inr ⟨B,mem_erase.mpr ⟨eq,hB⟩,rfl⟩
      · have inside (A) (hA : A ∈ R) : mask A ∈ xs :=
          (List.mem_cons.mp (sub A hA)).resolve_left (fun eq => hit ⟨A,hA,eq⟩)
        obtain ⟨t,mt,rep⟩ := ih size inside dis
        exact ⟨t,List.mem_append.mpr (Or.inr mt),rep⟩

end EFLSlots
