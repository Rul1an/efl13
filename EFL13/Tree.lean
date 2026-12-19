module
public import Std
@[expose] public section

/-! A coverage and colouring calculus for linear families of lines on a finite point set.
Line masks use bit i for point i. A family is a predicate on masks. -/
namespace EFLTree

def overlap (n a b : Nat) : Nat :=
  ((List.range n).filter (fun i => a.testBit i && b.testBit i)).length

def Linear (n : Nat) (F : Nat → Prop) : Prop :=
  ∀ a b, F a → F b → a ≠ b → overlap n a b ≤ 1

def Colourable (n k : Nat) (F : Nat → Prop) : Prop :=
  ∃ c : Nat → Fin k, ∀ a b, F a → F b → a ≠ b → 0 < overlap n a b → c a ≠ c b

/-- Only equally coloured, distinct lines meeting in *exactly* one point can conflict.
Two lines meeting in two or more points cannot occur in a linear completion. -/
def leafOK {k : Nat} (n : Nat) (active : List Nat) (c : Nat → Fin k) : Bool :=
  active.all fun a => active.all fun b =>
    a == b || c a != c b || overlap n a b != 1

theorem leaf_sound {n k : Nat} {F : Nat → Prop} {active : List Nat} {c : Nat → Fin k}
    (checked : leafOK n active c = true)
    (covers : ∀ a, F a → a ∈ active) (linear : Linear n F) : Colourable n k F := by
  refine ⟨c, ?_⟩
  intro a b ha hb hne hpos heq
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked a (covers a ha)) b (covers b hb)
  have he : overlap n a b = 1 := by
    have := linear a b ha hb hne
    omega
  simp [hne, heq, he] at h

/-- After a positive branch, a line on two points of the pivot line can be discarded,
unless it is the pivot line itself. -/
def keepWith (n x y : Nat) : Bool := x == y || decide (overlap n x y ≤ 1)

inductive Tree (k : Nat) where
  | leaf (c : Nat → Fin k)
  | split (pivot : Nat) (yes no : Tree k)

/-- Each child inherits the lines compatible with its decision. Unsupported empty-leaf
rules have no constructor. -/
def check {k : Nat} (n : Nat) (active : List Nat) : Tree k → Bool
  | .leaf c => leafOK n active c
  | .split x yes no =>
      check n (active.filter (keepWith n x)) yes &&
      check n (active.filter (fun y => y != x)) no

theorem check_sound {n k : Nat} (t : Tree k) {F : Nat → Prop} (linear : Linear n F) :
    ∀ active, (∀ a, F a → a ∈ active) → check n active t = true → Colourable n k F := by
  induction t with
  | leaf c =>
    intro active cover pass
    exact leaf_sound pass cover linear
  | split x yes no ihYes ihNo =>
    intro active cover pass
    obtain ⟨hp, hn⟩ := Bool.and_eq_true_iff.mp pass
    by_cases hx : F x
    · apply ihYes _ _ hp
      intro a ha
      apply List.mem_filter.mpr
      refine ⟨cover a ha, ?_⟩
      by_cases h : x = a
      · simp [keepWith, h]
      · simp [keepWith, linear _ _ hx ha h]
    · apply ihNo _ _ hn
      intro a ha
      apply List.mem_filter.mpr
      exact ⟨cover a ha, by simp [show a ≠ x from fun eq => hx (eq ▸ ha)]⟩

end EFLTree

namespace EFLTree

def shortMasks (n : Nat) : List Nat :=
  (List.range n).flatMap fun i =>
    ((List.range n).filter (i < ·)).flatMap fun j =>
      (2^i + 2^j) :: (((List.range n).filter (j < ·)).map fun k => 2^i + 2^j + 2^k)

def Short (n a : Nat) : Prop :=
  (∃ i j, i < j ∧ j < n ∧ a = 2^i + 2^j) ∨
  (∃ i j k, i < j ∧ j < k ∧ k < n ∧ a = 2^i + 2^j + 2^k)

theorem mem_shortMasks {n a : Nat} (h : Short n a) : a ∈ shortMasks n := by
  rcases h with ⟨i,j,hij,hjn,rfl⟩ | ⟨i,j,k,hij,hjk,hkn,rfl⟩
  · apply List.mem_flatMap.mpr
    refine ⟨i, List.mem_range.mpr (by omega), List.mem_flatMap.mpr ?_⟩
    exact ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjn, by simpa using hij⟩, by simp⟩
  · apply List.mem_flatMap.mpr
    refine ⟨i, List.mem_range.mpr (by omega), List.mem_flatMap.mpr ?_⟩
    refine ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simpa using hij⟩, ?_⟩
    apply List.mem_cons.mpr
    apply Or.inr
    exact List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr hkn, by simpa using hjk⟩, rfl⟩

def restrictBy (n : Nat) (fixed potential : List Nat) : List Nat :=
  potential.filter fun a => fixed.all fun b => keepWith n b a

theorem mem_restrictBy {n a : Nat} {fixed potential : List Nat} {F : Nat → Prop}
    (linear : Linear n F) (required : ∀ b ∈ fixed, F b) (ha : F a) (hp : a ∈ potential) :
    a ∈ restrictBy n fixed potential := by
  refine List.mem_filter.mpr ⟨hp, List.all_eq_true.mpr ?_⟩
  intro b hb
  by_cases h : b = a
  · simp [keepWith, h]
  · simp [keepWith, linear _ _ (required b hb) ha h]

end EFLTree
