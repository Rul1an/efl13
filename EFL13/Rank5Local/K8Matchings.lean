module
public import EFL13.Rank5Local.K8CatalogBridge
@[expose] public section

namespace EFLK8Rows.Matchings
open Finset Encode
attribute [local instance 2500] Finset.decidableDforallFinset
abbrev Index := Fin 28
abbrev Matching := Finset Index

namespace EflAux0359
def outsideMask (i : Index) : Nat := #[
  3,5,9,17,33,65,129,6,10,18,34,66,130,12,20,36,68,132,24,40,72,136,48,80,144,96,160,192][i.val]!
def apart (i j : Index) : Bool := outsideMask i &&& outsideMask j == 0
end EflAux0359
open EflAux0359 (outsideMask apart)
private theorem apart_spec : ∀ i j, apart i j = true ↔ Disjoint (block i) (block j) := by
  decide +kernel

/-- Extend only partial matchings still disjoint from the next edge. -/
def generate : List Index → List Matching
  | [] => [∅]
  | i :: is =>
    let rows := generate is
    rows ++ ((rows.filter (fun B => decide (∀ j ∈ B, apart i j = true))).map (insert i))

theorem complete {es : List Index} {B : Matching} (sub : ∀ j ∈ B, j ∈ es)
    (pairwise : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (block i) (block j)) :
    B ∈ generate es := by
  induction es generalizing B with
  | nil =>
    have empty : B = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => List.not_mem_nil (sub x hx))
    simp [empty,generate]
  | cons i is ih =>
    rw [generate,List.mem_append]
    by_cases inside : i ∈ B
    · let C := B.erase i
      have tail : ∀ j ∈ C, j ∈ is := by
        intro j hj
        exact (List.mem_cons.mp (sub j (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
      have mc := ih tail (fun x hx y hy => pairwise x (mem_erase.mp hx).2 y (mem_erase.mp hy).2)
      right
      apply List.mem_map.mpr
      refine ⟨C,List.mem_filter.mpr ⟨mc,?_⟩,insert_erase inside⟩
      apply decide_eq_true
      intro j hj
      have hj' : j ∈ C := hj
      exact (apart_spec i j).mpr (pairwise i inside j (mem_erase.mp hj').2 (Ne.symm (mem_erase.mp hj').1))
    · apply Or.inl (ih ?_ pairwise)
      intro j hj
      exact (List.mem_cons.mp (sub j hj)).resolve_left (fun eq => inside (eq ▸ hj))

def catalogue := generate (List.finRange 28)
theorem covers (ms : List Nat) (ok : Admissible ms) (i : Fin 4) :
    bits ms i ∈ catalogue := complete (fun j _ => List.mem_finRange j) (ok.matching i)

def counts := (List.range 5).map (fun n => (catalogue.filter (fun B => B.card == n)).length)
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
theorem sizes : counts = [1,28,210,420,105] := by decide +kernel
theorem cardinal : catalogue.length = 764 := by decide +kernel

end EFLK8Rows.Matchings
