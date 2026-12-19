module
public import EFL13.FourCells
public import EFL13.FourCode
@[expose] public section

namespace EFLFour
open Finset

/-- Four ordered triples in a linear family, using only directly decidable conditions. -/
def FourTriples (A B C D : Line) : Prop :=
  A.card = 3 ∧ B.card = 3 ∧ C.card = 3 ∧ D.card = 3 ∧
  (A ∩ B).card ≤ 1 ∧ (A ∩ C).card ≤ 1 ∧ (A ∩ D).card ≤ 1 ∧
  (B ∩ C).card ≤ 1 ∧ (B ∩ D).card ≤ 1 ∧ (C ∩ D).card ≤ 1

instance (A B C D : Line) : Decidable (FourTriples A B C D) := by
  unfold FourTriples
  infer_instance

private theorem list_sum (s : Fin 16 → ℕ) {xs : List (Fin 16)} (h : xs.Nodup) :
    ∑ i ∈ xs.toFinset, s i = (xs.map s).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨outside,nodup⟩ := List.nodup_cons.mp h
    simp [Finset.sum_insert, outside, ih nodup]

private theorem flatten (s : Fin 16 → ℕ) (T : Finset (Fin 16)) (xs : List (Fin 16))
    (eq : T = xs.toFinset) (nodup : xs.Nodup) : (xs.map s).sum = ∑ i ∈ T, s i :=
  eq ▸ (list_sum s nodup).symm

/-- Actual membership cells obey the four size equations and the six pair inequalities. -/
theorem feasible_signature (A B C D : Line) (h : FourTriples A B C D) :
    Feasible (signature A B C D) := by
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd⟩ := h
  let s := signature A B C D
  change Feasible s
  constructor
  · have eq := ((flatten s univ [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] (by decide +kernel) (by decide +kernel)).trans (total A B C D))
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc] using eq
  · have eq := ((flatten s (univ.filter (fun i => hasBit i 0)) [1,3,5,7,9,11,13,15] (by decide +kernel) (by decide +kernel)).trans (card_line A B C D 0)).trans a
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc] using eq
  · have eq := ((flatten s (univ.filter (fun i => hasBit i 1)) [2,3,6,7,10,11,14,15] (by decide +kernel) (by decide +kernel)).trans (card_line A B C D 1)).trans b
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc] using eq
  · have eq := ((flatten s (univ.filter (fun i => hasBit i 2)) [4,5,6,7,12,13,14,15] (by decide +kernel) (by decide +kernel)).trans (card_line A B C D 2)).trans c
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc] using eq
  · have eq := ((flatten s (univ.filter (fun i => hasBit i 3)) [8,9,10,11,12,13,14,15] (by decide +kernel) (by decide +kernel)).trans (card_line A B C D 3)).trans d
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc] using eq
  · have eq := ((flatten s (univ.filter (fun i => hasBit i 0 ∧ hasBit i 1)) [3,7,11,15] (by decide +kernel) (by decide +kernel)).trans (card_pair A B C D 0 1)).trans_le ab
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc] using eq
  · have eq := ((flatten s (univ.filter (fun i => hasBit i 0 ∧ hasBit i 2)) [5,7,13,15] (by decide +kernel) (by decide +kernel)).trans (card_pair A B C D 0 2)).trans_le ac
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc] using eq
  · have eq := ((flatten s (univ.filter (fun i => hasBit i 0 ∧ hasBit i 3)) [9,11,13,15] (by decide +kernel) (by decide +kernel)).trans (card_pair A B C D 0 3)).trans_le ad
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc] using eq
  · have eq := ((flatten s (univ.filter (fun i => hasBit i 1 ∧ hasBit i 2)) [6,7,14,15] (by decide +kernel) (by decide +kernel)).trans (card_pair A B C D 1 2)).trans_le bc
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc] using eq
  · have eq := ((flatten s (univ.filter (fun i => hasBit i 1 ∧ hasBit i 3)) [10,11,14,15] (by decide +kernel) (by decide +kernel)).trans (card_pair A B C D 1 3)).trans_le bd
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc] using eq
  · have eq := ((flatten s (univ.filter (fun i => hasBit i 2 ∧ hasBit i 3)) [12,13,14,15] (by decide +kernel) (by decide +kernel)).trans (card_pair A B C D 2 3)).trans_le cd
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc] using eq

end EFLFour
