module
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Basic
@[expose] public section

namespace EFLFour

/-- Constraints on the sixteen labelled Venn cells for four linear triples. -/
structure Feasible (s : Fin 16 → ℕ) : Prop where
  total : s 0 + s 1 + s 2 + s 3 + s 4 + s 5 + s 6 + s 7 + s 8 + s 9 + s 10 + s 11 + s 12 + s 13 + s 14 + s 15 = 13
  cardA : s 1 + s 3 + s 5 + s 7 + s 9 + s 11 + s 13 + s 15 = 3
  cardB : s 2 + s 3 + s 6 + s 7 + s 10 + s 11 + s 14 + s 15 = 3
  cardC : s 4 + s 5 + s 6 + s 7 + s 12 + s 13 + s 14 + s 15 = 3
  cardD : s 8 + s 9 + s 10 + s 11 + s 12 + s 13 + s 14 + s 15 = 3
  pairAB : s 3 + s 7 + s 11 + s 15 ≤ 1
  pairAC : s 5 + s 7 + s 13 + s 15 ≤ 1
  pairAD : s 9 + s 11 + s 13 + s 15 ≤ 1
  pairBC : s 6 + s 7 + s 14 + s 15 ≤ 1
  pairBD : s 10 + s 11 + s 14 + s 15 ≤ 1
  pairCD : s 12 + s 13 + s 14 + s 15 ≤ 1

namespace EflAux0003
/-- Least significant bit first, in increasing order of the eleven shared masks. -/
def shared (s : Fin 16 → ℕ) : List ℕ := [s 3, s 5, s 6, s 7, s 9, s 10, s 11, s 12, s 13, s 14, s 15]

def pack : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + 2 * pack xs

end EflAux0003
open EflAux0003 (shared pack)
def code (s : Fin 16 → ℕ) : ℕ := pack (shared s)

namespace EflAux0003
def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, c => c % 2 :: unpack k (c / 2)

end EflAux0003
open EflAux0003 (unpack)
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

private theorem shared_small {s : Fin 16 → ℕ} (h : Feasible s) : ∀ x ∈ shared s, x ≤ 1 := by
  obtain ⟨_,_,_,_,_,ab,ac,ad,bc,bd,cd⟩ := h
  intro x hx
  simp only [shared,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem code_lt {s : Fin 16 → ℕ} (h : Feasible s) : code s < 2048 :=
  by
    have bound := pack_lt (xs := shared s) (shared_small h)
    change pack (shared s) < 2 ^ 11 at bound
    exact bound

private theorem restore {s : Fin 16 → ℕ} (h : Feasible s) : unpack 11 (code s) = shared s :=
  unpack_pack (xs := shared s) (shared_small h)

/-- Each of the six anchor pairs may contain at most one common point. -/
def valid (c : ℕ) : Bool :=
  let v := unpack 11 c
  decide (c < 2048 ∧
    v[0]?.getD 0 + v[3]?.getD 0 + v[6]?.getD 0 + v[10]?.getD 0 ≤ 1 ∧
    v[1]?.getD 0 + v[3]?.getD 0 + v[8]?.getD 0 + v[10]?.getD 0 ≤ 1 ∧
    v[4]?.getD 0 + v[6]?.getD 0 + v[8]?.getD 0 + v[10]?.getD 0 ≤ 1 ∧
    v[2]?.getD 0 + v[3]?.getD 0 + v[9]?.getD 0 + v[10]?.getD 0 ≤ 1 ∧
    v[5]?.getD 0 + v[6]?.getD 0 + v[9]?.getD 0 + v[10]?.getD 0 ≤ 1 ∧
    v[7]?.getD 0 + v[8]?.getD 0 + v[9]?.getD 0 + v[10]?.getD 0 ≤ 1)

theorem valid_code {s : Fin 16 → ℕ} (h : Feasible s) : valid (code s) = true := by
  simp only [valid,restore h,decide_eq_true_eq]
  exact ⟨code_lt h,h.pairAB,h.pairAC,h.pairAD,h.pairBC,h.pairBD,h.pairCD⟩

theorem signature_eq_of_code_eq {s t : Fin 16 → ℕ} (hs : Feasible s) (ht : Feasible t)
    (h : code s = code t) : ∀ i, s i = t i := by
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

end EFLFour
