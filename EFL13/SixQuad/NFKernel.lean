module
public import Std
@[expose] public section

/-! Ground NF15 computations, isolated from the geometric proof imports. -/

namespace NFKernel

abbrev Point := Fin 13
abbrev Witness := Nat × List Nat

def pointMap (f : List Nat) (i : Point) : Point :=
  ⟨f.getD i.val 0 % 13, Nat.mod_lt _ (by decide)⟩

def remapOn (f : Point → Point) (m : Nat) : List Point → Nat
  | [] => 0
  | x :: xs =>
    (if m.testBit x.val then 2 ^ (f x).val else 0) ||| remapOn f m xs

def remap (f : Point → Point) (m : Nat) : Nat := remapOn f m (List.finRange 13)

def subset (a b : List Nat) : Bool := a.all (fun m => b.contains m)

def check (reps : List (List Nat)) (bs s : List Nat) (w : Witness) : Bool :=
  let f := pointMap w.2
  let img := (reps.getD w.1 []).map (remap f)
  let target := bs ++ s
  decide ((List.ofFn f).Nodup) && subset img target && subset target img && decide (w.1 < 28)

def paired {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: l, b :: m => p a b && paired p l m
  | _, _ => false

def countBits (m : Nat) : Nat := ((List.finRange 13).filter fun x => m.testBit x.val).length

def caseKey (a b c : Nat) (on : Bool) : Nat :=
  if a = 0 ∧ b = 0 ∧ c = 0 then 0 else if a = 0 ∧ b = 0 ∧ c = 1 ∧ on = false then 1
  else if a = 1 ∧ b = 0 ∧ c = 0 then 2 else if a = 1 ∧ b = 0 ∧ c = 1 ∧ on = false then 3
  else if a = 1 ∧ b = 1 ∧ c = 0 then 4 else if a = 1 ∧ b = 1 ∧ c = 1 ∧ on = false then 5
  else if a = 1 ∧ b = 1 ∧ c = 1 ∧ on = true then 6 else 7

def caseMask (a b : Nat) : Nat :=
  let af := countBits (a &&& 31)
  let bf := countBits (b &&& 31)
  let ab := countBits (a &&& b)
  caseKey (max af bf) (min af bf) ab (decide (ab = 1 ∧ countBits ((a &&& b) &&& 31) = ab))

def pairMask (k a b : Nat) : Bool := decide (countBits (a &&& b) ≤ 1 ∧ k ≤ caseMask a b)

/-- A disjoint leaf of the combination recurrence, fixing the first two masks. -/
def leaf (k a b : Nat) (rest : List Nat) : List (List Nat) :=
  if pairMask k a b then
    (rest.reverse.filter (fun c => pairMask k a c && pairMask k b c)).map (fun c => [a,b,c])
  else []

/-- Contributions in the library's exclude-first then include-first order. -/
def layer (k a : Nat) : List Nat → List (List Nat)
  | [] => []
  | b :: rest => layer k a rest ++ leaf k a b rest

def layers : List Nat → List (Nat × List Nat)
  | [] => []
  | a :: rest => layers rest ++ [(a, rest)]

def rows (k : Nat) (parts : List (Nat × List Nat)) : List (List Nat) :=
  parts.flatMap (fun (a, rest) => layer k a rest)

theorem paired_append {α β : Type} {p : α → β → Bool}
    {xs ys : List α} {us vs : List β} (h₁ : paired p xs us = true) (h₂ : paired p ys vs = true) :
    paired p (xs ++ ys) (us ++ vs) = true := by
  induction xs generalizing us with
  | nil => cases us <;> simp_all [paired]
  | cons x xs ih =>
    cases us with
    | nil => simp [paired] at h₁
    | cons u us =>
      simp only [paired, Bool.and_eq_true, List.cons_append] at h₁ ⊢
      exact ⟨h₁.1, ih h₁.2⟩

theorem rows_append (k : Nat) (a b : List (Nat × List Nat)) :
    rows k (a ++ b) = rows k a ++ rows k b := by
  simp [rows, List.flatMap_append]

theorem block_append {k : Nat} {rep : List (List Nat)} {m : List Nat}
    {a b : List (Nat × List Nat)} {w v : List Witness}
    (h₁ : paired (check rep m) (rows k a) w = true)
    (h₂ : paired (check rep m) (rows k b) v = true) :
    paired (check rep m) (rows k (a ++ b)) (w ++ v) = true := by
  rw [rows_append]
  exact paired_append h₁ h₂

end NFKernel
