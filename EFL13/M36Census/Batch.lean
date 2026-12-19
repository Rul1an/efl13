module
public import EFL13.M36Census.Check
@[expose] public section

namespace EFLM36Census
open Finset EFL13Geometry EFLThreeFivesM25 EFLM34Overlap

def every {α : Type*} (pr : α → Prop) : List α → Prop
  | [] => True
  | h::t => pr h ∧ every pr t

theorem mem_every {α : Type*} {pr : α → Prop} (xs : List α) (h : every pr xs) : ∀ x ∈ xs, pr x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro y mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact h.1
    · exact ih h.2 _ m

theorem branching (pre : Matrix) (n k d : Nat) (ks ds : List Nat) (rows : List Bits)
    (eq : children n (k::ks) (d::ds) = rows)
    (ok : every (fun bs => Node (pre ++ [bs]) n (growKeys ks bs) (deduct ds bs)) rows) :
    Node pre (n+1) (k::ks) (d::ds) := by
  apply node_step
  rw [eq]
  exact mem_every rows ok

theorem pair_graph (es : List Edge) (ne : es.all (fun e => e.1 != e.2) = true) : PairGraph (family es) := by
  intro L l
  obtain ⟨e,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp l)
  have different : e.1 ≠ e.2 := by simpa using List.all_eq_true.mp ne e m
  simp [line,different]
end EFLM36Census
