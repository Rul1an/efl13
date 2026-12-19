module
public import EFL13.M33Three.FiveCells

@[expose] public section
namespace EFL13M33Three.FiveBoard
open FiveRup

inductive Ban where
  | point (x : Nat) (is : List Nat)
  | three (x y z i : Nat)
  | pair (x y i j : Nat)
  | common (x y i : Nat)

def Ban.bits : Ban → List Nat
  | .point x is => is.map (idx x)
  | .three x y z i => [idx x i, idx y i, idx z i]
  | .pair x y i j => [idx x i, idx x j, idx y i, idx y j]
  | .common x y i => [idx x i,idx y i]

def Ban.legal (p : Shape) : Ban → Bool
  | .point x is => decide (x < width p ∧ 4 < num p x + is.length ∧ is.Nodup) &&
      is.all (fun i => decide (i < 4))
  | .three x y z i => decide (x < y ∧ y < z ∧ z < width p ∧ i < 4)
  | .pair x y i j => decide (x < y ∧ y < width p ∧ i < j ∧ j < 4)
  | .common x y i => decide (x < y ∧ y < p.n ∧ y < width p ∧ i < 4)

def Safe (p : Shape) (v : Model) :=
  ∀ b : Ban, b.legal p = true → ∃ j ∈ b.bits, v j = false

def Solved (p : Shape) := ∀ v, Safe p v → Colour (cells p) v 0 0

def check (p : Shape) (c : Clause) : Sum Nat Ban → Bool
  | .inl w => paint c.1 (cells p) w 0 0
  | .inr b => b.legal p && b.bits.all (fun j => c.2.testBit j)

def proves (p : Shape) (v : Model) (c : Clause) := holds v c ∨ Colour (cells p) v 0 0

theorem sound {p : Shape} {c : Clause} {tag : Sum Nat Ban} {v : Model}
    (pass : check p c tag = true) (hv : Safe p v) : proves p v c := by
  cases tag with
  | inl w =>
    by_cases h : holds v c
    · exact .inl h
    apply Or.inr
    apply painted (w := w) (m := c.1) pass
    intro i hi
    cases e : v i
    · rfl
    exact False.elim (h (.inl ⟨i,hi,e⟩))
  | inr b =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨i,hi,e⟩ := hv _ l
    exact .inl (.inr ⟨i,List.all_eq_true.mp r _ hi,e⟩)

def sequence (p : Shape) : List Clause → List (Sum Nat Ban) → Bool
  | [], [] => true
  | c::cs, a::as => check p c a && sequence p cs as
  | _, _ => false

def Verified (p : Shape) (cs : List Clause) :=
  ∀ v, Safe p v → ∀ c ∈ cs, proves p v c

theorem verify {p : Shape} {cs : List Clause} {hints : List (Sum Nat Ban)}
    (pass : sequence p cs hints = true) : Verified p cs := by
  intro v hv c hc
  induction cs generalizing hints with
  | nil => simp at hc
  | cons d ds ih =>
    cases hints with
    | nil => contradiction
    | cons h hs =>
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp pass
      rcases List.mem_cons.mp hc with e|e
      · subst c; exact sound l hv
      exact ih r e

theorem join {p : Shape} {xs ys : List Clause}
    (l : Verified p xs) (r : Verified p ys) : Verified p (xs ++ ys) := by
  intro v hv c hc
  exact (List.mem_append.mp hc).elim (l v hv c) (r v hv c)

theorem solve {p : Shape} {cs : List Clause} (pass : Verified p cs)
    (refute : ∀ v, (∀ c ∈ cs, holds v c) → False) : Solved p := by
  intro v hv
  apply Classical.byContradiction
  intro no
  exact refute v (fun c h => (pass v hv c h).resolve_right no)

end EFL13M33Three.FiveBoard
