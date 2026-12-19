module
public import EFL13.M64.Assembly
@[expose] public section

namespace EFL64Assembly
open EFL64Geometry

def TableAt (i : Fin 1419) : Prop :=
  ∃ (S : Anchors) (rows : List (Line × Point)), kinds S = targets i ∧ EFLLiteral.Valid S rows

def CoversRange {n : ℕ} (Goal : Fin n → Prop) (lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i.val → i.val < hi → Goal i

def offsetIndex {n lo width : ℕ} (bound : lo + width ≤ n) (i : Fin width) : Fin n :=
  ⟨lo + i.val, by have := i.isLt; omega⟩

theorem fromOffset {n lo width : ℕ} {Goal : Fin n → Prop}
    (bound : lo + width ≤ n) (localProof : ∀ j, Goal (offsetIndex bound j)) :
    CoversRange Goal lo (lo + width) := by
  intro i low high
  let j : Fin width := ⟨i.val - lo,by omega⟩
  have eq : offsetIndex bound j = i := by
    apply Fin.ext
    change lo + (i.val - lo) = i.val
    omega
  exact eq ▸ localProof j

theorem join {n lo mid hi : ℕ} {Goal : Fin n → Prop}
    (left : CoversRange Goal lo mid) (right : CoversRange Goal mid hi) :
    CoversRange Goal lo hi := by
  intro i low high
  by_cases cut : i.val < mid
  · exact left i low cut
  · exact right i (Nat.le_of_not_gt cut) high

theorem tables_of_range (tables : CoversRange TableAt 0 1419) : TargetTables :=
  fun i => tables i (Nat.zero_le _) i.isLt

theorem parents_of_range (parents : CoversRange ParentCoverage 0 250) :
    ∀ i, ParentCoverage i :=
  fun i => parents i (Nat.zero_le _) i.isLt

end EFL64Assembly
