module
public import EFL13.M33Three.ReciprocalTwoBatchMini57Bridge
@[expose] public section
namespace EFL13M33Three.QuadNine.CellTree
open Finset
variable {α : Type} [DecidableEq α]

/-- Every deletion set of size at most d preserves a witness avoiding b. -/
def Safe (ok : Finset α → Prop) (d : ℕ) (b : Finset α) :=
  ∀ k : Finset α, k.card ≤ d → ∃ w, ok w ∧ Disjoint w (b ∪ k)

/-- Branch only on cells used by a witness at the current node. -/
def Tree (ok : Finset α → Prop) : ℕ → Finset α → Prop
  | 0,b => ∃ w, ok w ∧ Disjoint w b
  | d+1,b => ∃ w, ok w ∧ Disjoint w b ∧ ∀ x ∈ w, Tree ok d (insert x b)

theorem exactTree (ok : Finset α → Prop) (d : ℕ) (b : Finset α) :
    Tree ok d b ↔ Safe ok d b := by
  induction d generalizing b with
  | zero =>
    rw [Tree]
    constructor
    · intro h k le
      have empty := card_eq_zero.mp (Nat.eq_zero_of_le_zero le)
      simpa only [empty,union_empty] using h
    · intro h
      simpa only [union_empty] using h ∅ (by simp)
  | succ d ih =>
    rw [Tree]
    constructor
    · rintro ⟨w,good,avoid,next⟩ k small
      by_cases misses : Disjoint w k
      · exact ⟨w,good,disjoint_union_right.mpr ⟨avoid,misses⟩⟩
      obtain ⟨x,hit,dead⟩ := not_disjoint_iff.mp misses
      obtain ⟨u,h,s⟩ := (ih _).mp (next x hit) (k.erase x)
        (by rw [card_erase_of_mem dead]; omega)
      refine ⟨u,h,disjoint_left.mpr ?_⟩
      intro y hy target
      apply disjoint_left.mp s hy
      rcases mem_union.mp target with old|kill
      · exact mem_union_left _ (mem_insert_of_mem old)
      by_cases e : y = x
      · exact mem_union_left _ (mem_insert.mpr (.inl e))
      exact mem_union_right _ (mem_erase.mpr ⟨e,kill⟩)
    · intro h
      obtain ⟨w,good,avoid⟩ := h ∅ (by simp)
      rw [union_empty] at avoid
      refine ⟨w,good,avoid,fun x _ => (ih _).mpr ?_⟩
      intro k small
      obtain ⟨u,v,s⟩ := h (insert x k) ((card_insert_le x k).trans (by omega))
      refine ⟨u,v,disjoint_left.mpr ?_⟩
      intro y hy target
      apply disjoint_left.mp s hy
      simp only [mem_union,mem_insert] at target ⊢
      tauto

theorem quota (ok : Board → Prop) {d : ℕ} (tree : Tree ok d ∅)
    (dead : Board) (bound : dead.card ≤ d) : ∃ w, ok w ∧ Disjoint w dead := by
  simpa only [empty_union] using (exactTree _ _ _).mp tree dead bound

end EFL13M33Three.QuadNine.CellTree
