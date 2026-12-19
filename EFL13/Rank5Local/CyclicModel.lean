module
public import EFL13.Rank5Local.CyclicData
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic
@[expose] public section

namespace EFLCyclicSupply
open Finset
abbrev E := Fin 15
abbrev V := Fin 6
abbrev C := Fin 6

def touches (e : E) (x : V) : Bool := (ends e).1 == x || (ends e).2 == x
def meet (e f : E) : Bool := touches e (ends f).1 || touches e (ends f).2
def Matching (M : Finset E) : Prop := ∀ i ∈ M, ∀ j ∈ M, i ≠ j → meet i j = false

private def matchList : List E → List (Finset E)
  | [] => [∅]
  | i :: tail =>
    let ms := matchList tail
    ms ++ (ms.filter (fun m => decide (∀ j ∈ m, meet i j = false))).map (insert i)

private theorem list_covers (xs : List E) (M : Finset E) (matching : Matching M)
    (sub : ∀ j ∈ M, j ∈ xs) : M ∈ matchList xs := by
  induction xs generalizing M with
  | nil =>
    have : M = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => by simpa using sub x hx)
    simp [this, matchList]
  | cons i xs ih =>
    rw [matchList, List.mem_append]
    by_cases h : i ∈ M
    · right
      have sub' {j} (hj : j ∈ M.erase i) := mem_erase.mp hj
      have hm : M.erase i ∈ matchList xs := ih _ (fun j hj k hk => matching j (sub' hj).2 k (sub' hk).2)
        (fun j hj => (List.mem_cons.mp (sub j (sub' hj).2)).resolve_left (sub' hj).1)
      apply List.mem_map.mpr
      refine ⟨M.erase i, List.mem_filter.mpr ⟨hm, ?_⟩, insert_erase h⟩
      apply decide_eq_true
      intro j hj
      exact matching i h j (sub' hj).2 (sub' hj).1.symm
    · left
      apply ih _ matching
      intro j hj
      rcases List.mem_cons.mp (sub j hj) with eq | ht
      · exact False.elim (h (eq ▸ hj))
      · exact ht

private theorem completion_table :
    ∀ M ∈ matchList (List.finRange 15), ∃ i : Fin 15, M ⊆ perfect i := by
  have check : (matchList (List.finRange 15)).all (fun M =>
      (List.finRange 15).any (fun i => decide (M ⊆ perfect i))) = true := by decide +kernel
  intro M hm
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp (List.all_eq_true.mp check M hm)
  exact ⟨i, of_decide_eq_true hi⟩

theorem has_completion (M : Finset E) (hm : Matching M) : ∃ i : Fin 15, M ⊆ perfect i :=
  completion_table _ (list_covers _ M hm (fun j _ => List.mem_finRange j))

def edgeColor (p : Fin 12) (e : E) : C := label p (ends e).1 + label p (ends e).2
def extraColor (p : Fin 12) (y : V) : C := label p y + label p y
def owner (p : Fin 12) (y : V) : Fin 3 := ⟨(label p y).val / 2, by have := (label p y).isLt; omega⟩
def newUses (p : Fin 12) (c : C) : Finset (Fin 3) :=
  ((univ : Finset V).filter (fun y => extraColor p y = c)).image (owner p)

def Geometry (p : Fin 12) : Prop :=
  (∀ i j : E, i ≠ j → meet i j = true → edgeColor p i ≠ edgeColor p j) ∧
  (∀ i : E, ∀ y : V, touches i y = true → edgeColor p i ≠ extraColor p y) ∧
  (∀ a : Fin 3, ((univ : Finset V).filter (fun y => owner p y = a)).card = 2) ∧
  (∀ x y : V, x ≠ y → owner p x = owner p y → extraColor p x ≠ extraColor p y)

def Fits (p : Fin 12) (A B : Finset E) : Prop :=
  (∀ i ∈ A, ∀ j ∈ A, i ≠ j → edgeColor p i ≠ edgeColor p j) ∧
  (∀ i ∈ B, ∀ j ∈ B, i ≠ j → edgeColor p i ≠ edgeColor p j) ∧
  (∀ c : C, (newUses p c).card + (if c ∈ A.image (edgeColor p) then 1 else 0) +
      (if c ∈ B.image (edgeColor p) then 1 else 0) ≤ 3)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
end EFLCyclicSupply
