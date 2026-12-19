module
public import EFL13.FourCells
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL4Long
open Finset EFLFour

structure Widths where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def Widths.total (w : Widths) : ℕ := w.a + w.b + w.c + w.d

def widths (A B C D : Line) : Widths := ⟨A.card,B.card,C.card,D.card⟩

/-- The order, the four lengths and the six pair budgets of the Venn cells. -/
structure Shape (w : Widths) (s : Fin 16 → ℕ) : Prop where
  total : s 0 + s 1 + s 2 + s 3 + s 4 + s 5 + s 6 + s 7 + s 8 + s 9 + s 10 + s 11 + s 12 + s 13 + s 14 + s 15 = 13
  cardA : s 1 + s 3 + s 5 + s 7 + s 9 + s 11 + s 13 + s 15 = w.a
  cardB : s 2 + s 3 + s 6 + s 7 + s 10 + s 11 + s 14 + s 15 = w.b
  cardC : s 4 + s 5 + s 6 + s 7 + s 12 + s 13 + s 14 + s 15 = w.c
  cardD : s 8 + s 9 + s 10 + s 11 + s 12 + s 13 + s 14 + s 15 = w.d
  pairAB : s 3 + s 7 + s 11 + s 15 ≤ 1
  pairAC : s 5 + s 7 + s 13 + s 15 ≤ 1
  pairAD : s 9 + s 11 + s 13 + s 15 ≤ 1
  pairBC : s 6 + s 7 + s 14 + s 15 ≤ 1
  pairBD : s 10 + s 11 + s 14 + s 15 ≤ 1
  pairCD : s 12 + s 13 + s 14 + s 15 ≤ 1

namespace EflAux0004
def shared (s : Fin 16 → ℕ) : List ℕ :=
  [s 3,s 5,s 6,s 7,s 9,s 10,s 11,s 12,s 13,s 14,s 15]

def pack : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + 2 * pack xs

end EflAux0004
open EflAux0004 (shared pack)
def word (s : Fin 16 → ℕ) : ℕ := pack (shared s)

namespace EflAux0004
def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, c => c % 2 :: unpack k (c / 2)

end EflAux0004
open EflAux0004 (unpack)
private theorem unpack_pack {xs : List ℕ} (h : ∀ x ∈ xs, x ≤ 1) :
    unpack xs.length (pack xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have bit := h x List.mem_cons_self
    have rest := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    change (x + 2 * pack xs) % 2 :: unpack xs.length ((x + 2 * pack xs) / 2) = x :: xs
    rw [show (x + 2 * pack xs) % 2 = x by omega, show (x + 2 * pack xs)/2 = pack xs by omega, rest]

private theorem pack_lt {xs : List ℕ} (h : ∀ x ∈ xs, x ≤ 1) : pack xs < 2 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have bit := h x List.mem_cons_self
    have rest := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [pack,List.length_cons,Nat.pow_succ]
    omega

private theorem shared_small {w s} (h : Shape w s) : ∀ x ∈ shared s, x ≤ 1 := by
  obtain ⟨_,_,_,_,_,ab,ac,ad,bc,bd,cd⟩ := h
  intro x hx
  simp only [shared,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem word_lt {w s} (h : Shape w s) : word s < 2048 := by
  have bound := pack_lt (xs := shared s) (shared_small h)
  change pack (shared s) < 2 ^ 11 at bound
  exact bound

private theorem restore {w s} (h : Shape w s) : unpack 11 (word s) = shared s :=
  unpack_pack (xs := shared s) (shared_small h)

def compatible (k : ℕ) : Bool :=
  let v := unpack 11 k
  decide (k < 2048 ∧
    v[0]?.getD 0 + v[3]?.getD 0 + v[6]?.getD 0 + v[10]?.getD 0 ≤ 1 ∧
    v[1]?.getD 0 + v[3]?.getD 0 + v[8]?.getD 0 + v[10]?.getD 0 ≤ 1 ∧
    v[4]?.getD 0 + v[6]?.getD 0 + v[8]?.getD 0 + v[10]?.getD 0 ≤ 1 ∧
    v[2]?.getD 0 + v[3]?.getD 0 + v[9]?.getD 0 + v[10]?.getD 0 ≤ 1 ∧
    v[5]?.getD 0 + v[6]?.getD 0 + v[9]?.getD 0 + v[10]?.getD 0 ≤ 1 ∧
    v[7]?.getD 0 + v[8]?.getD 0 + v[9]?.getD 0 + v[10]?.getD 0 ≤ 1)

def savings (k : ℕ) : ℕ :=
  let v := unpack 11 k
  v[0]?.getD 0 + v[1]?.getD 0 + v[2]?.getD 0 + 2*v[3]?.getD 0 +
  v[4]?.getD 0 + v[5]?.getD 0 + 2*v[6]?.getD 0 + v[7]?.getD 0 +
  2*v[8]?.getD 0 + 2*v[9]?.getD 0 + 3*v[10]?.getD 0

def fits (w : Widths) (k : ℕ) : Bool := decide (w.total ≤ 13 + savings k)

theorem compatible_word {w s} (h : Shape w s) : compatible (word s) = true := by
  simp only [compatible,restore h,decide_eq_true_eq]
  exact ⟨word_lt h,h.pairAB,h.pairAC,h.pairAD,h.pairBC,h.pairBD,h.pairCD⟩

theorem fits_word {w s} (h : Shape w s) : fits w (word s) = true := by
  simp only [fits,savings,restore h,shared,decide_eq_true_eq]
  obtain ⟨total,a,b,c,d,_,_,_,_,_,_⟩ := h
  change w.a + w.b + w.c + w.d ≤ 13 +
    (s 3 + s 5 + s 6 + 2*s 7 + s 9 + s 10 + 2*s 11 + s 12 + 2*s 13 + 2*s 14 + 3*s 15)
  omega

private theorem savings_le_pairs (s : Fin 16 → ℕ) :
    s 3 + s 5 + s 6 + 2*s 7 + s 9 + s 10 + 2*s 11 + s 12 + 2*s 13 + 2*s 14 + 3*s 15 ≤
    (s 3 + s 7 + s 11 + s 15) + (s 5 + s 7 + s 13 + s 15) +
    (s 9 + s 11 + s 13 + s 15) + (s 6 + s 7 + s 14 + s 15) +
    (s 10 + s 11 + s 14 + s 15) + (s 12 + s 13 + s 14 + s 15) := by
  omega

theorem total_le {w s} (h : Shape w s) : w.total ≤ 19 := by
  have fitsSize : w.total ≤ 13 + savings (word s) := of_decide_eq_true (fits_word h)
  have cost : savings (word s) ≤ 6 := by
    have pairSum := Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h.pairAB h.pairAC) h.pairAD)
        h.pairBC) h.pairBD) h.pairCD
    rw [savings,restore h]
    change s 3 + s 5 + s 6 + 2*s 7 + s 9 + s 10 + 2*s 11 + s 12 + 2*s 13 + 2*s 14 + 3*s 15 ≤ 6
    exact (savings_le_pairs s).trans pairSum
  omega

theorem signature_eq_of_word {w s t} (hs : Shape w s) (ht : Shape w t)
    (h : word s = word t) : ∀ i, s i = t i := by
  have v := congrArg (unpack 11) h
  rw [restore hs,restore ht] at v
  simp only [shared,List.cons.injEq,and_true] at v
  obtain ⟨h3, h5, h6, h7, h9, h10, h11, h12, h13, h14, h15⟩ := v
  have h1 : s 1 = t 1 := by have a := hs.cardA; have b := ht.cardA; omega
  have h2 : s 2 = t 2 := by have a := hs.cardB; have b := ht.cardB; omega
  have h4 : s 4 = t 4 := by have a := hs.cardC; have b := ht.cardC; omega
  have h8 : s 8 = t 8 := by have a := hs.cardD; have b := ht.cardD; omega
  have h0 : s 0 = t 0 := by have a := hs.total; have b := ht.total; omega
  intro i
  fin_cases i <;> assumption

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

/-- The point geometry gives the size and shared-cell equations. -/
theorem shape (A B C D : Line)
    (ab : (A ∩ B).card ≤ 1) (ac : (A ∩ C).card ≤ 1) (ad : (A ∩ D).card ≤ 1)
    (bc : (B ∩ C).card ≤ 1) (bd : (B ∩ D).card ≤ 1) (cd : (C ∩ D).card ≤ 1) :
    Shape (widths A B C D) (signature A B C D) := by
  let s := signature A B C D
  change Shape (widths A B C D) s
  constructor
  · have eq := ((flatten s univ [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] (by decide +kernel) (by decide +kernel)).trans (total A B C D))
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc] using eq
  · have eq := ((flatten s (univ.filter (fun i => hasBit i 0)) [1,3,5,7,9,11,13,15] (by decide +kernel) (by decide +kernel)).trans (card_line A B C D 0))
    rw [show (EFLFour.lines A B C D 0) = A from rfl] at eq
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc,widths] using eq
  · have eq := ((flatten s (univ.filter (fun i => hasBit i 1)) [2,3,6,7,10,11,14,15] (by decide +kernel) (by decide +kernel)).trans (card_line A B C D 1))
    rw [show (EFLFour.lines A B C D 1) = B from rfl] at eq
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc,widths] using eq
  · have eq := ((flatten s (univ.filter (fun i => hasBit i 2)) [4,5,6,7,12,13,14,15] (by decide +kernel) (by decide +kernel)).trans (card_line A B C D 2))
    rw [show (EFLFour.lines A B C D 2) = C from rfl] at eq
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc,widths] using eq
  · have eq := ((flatten s (univ.filter (fun i => hasBit i 3)) [8,9,10,11,12,13,14,15] (by decide +kernel) (by decide +kernel)).trans (card_line A B C D 3))
    rw [show (EFLFour.lines A B C D 3) = D from rfl] at eq
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc,widths] using eq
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

end EFL4Long
