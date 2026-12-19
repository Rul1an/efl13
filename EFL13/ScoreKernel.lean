module
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Int.Basic
@[expose] public section

namespace EFL13HeavyScore21

abbrev T := Fin 7
abbrev K := Fin 3

def vec {α : Type} (a b c : α) (j : K) : α := ([a,b,c] : List α).get j

def rank : K → Nat := vec 2 3 5
def totals : K → Nat := vec 3 15 3
def constant : K → Int := vec 6 6 (-6)

def entry (i : T) : Nat × Nat × Nat :=
  ([(0,0,3),(0,2,2),(0,4,1),(0,6,0),(2,1,2),(2,3,1),(2,5,0)] :
    List (Nat × Nat × Nat)).get i

def uses (i : T) : K → Nat := vec (entry i).1 (entry i).2.1 (entry i).2.2

def mu (i : T) : K → Int :=
  let v := ([(0,0,-2),(0,-3,0),(0,-2,2),(0,-1,0),(-3,-2,1),(-3,-1,3),(-3,0,0)] :
      List (Int × Int × Int)).get i
  vec v.1 v.2.1 v.2.2

def weighted (a : Nat × Nat × Nat) := a.1 + 2*a.2.1 + 4*a.2.2

private theorem type_check :
    (List.range 4).all (fun p => (List.range 7).all (fun t => (List.range 4).all (fun f =>
      decide (weighted (p,t,f) ≠ 12) || (List.finRange 7).any (fun i => decide (entry i = (p,t,f)))))) =
      true := by decide +kernel

theorem type_sound {p t f : Nat} (hp : p ≤ 3) (ht : t ≤ 6) (hf : f ≤ 3)
    (w : p + 2*t + 4*f = 12) : ∃ i : T, entry i = (p,t,f) := by
  have a := List.all_eq_true.mp type_check p (List.mem_range.mpr (by omega))
  have b := List.all_eq_true.mp a t (List.mem_range.mpr (by omega))
  have c := List.all_eq_true.mp b f (List.mem_range.mpr (by omega))
  rcases Bool.or_eq_true_iff.mp c with neg | pos
  · exact (of_decide_eq_true neg w).elim
  · obtain ⟨i,_,h⟩ := List.any_eq_true.mp pos
    exact ⟨i,of_decide_eq_true h⟩

private theorem weight_check : (List.finRange 7).all (fun i =>
    decide ((uses i 0 : Int) * mu i 0 + (uses i 1 : Int) * mu i 1 +
      (uses i 2 : Int) * mu i 2 = -6)) = true := by decide +kernel

theorem weight_sound (i : T) :
    (uses i 0 : Int) * mu i 0 + (uses i 1 : Int) * mu i 1 +
      (uses i 2 : Int) * mu i 2 = -6 :=
  of_decide_eq_true (List.all_eq_true.mp weight_check i (List.mem_finRange i))

def neighbors (i : T) : Nat := uses i 0 + uses i 1 + uses i 2 - 1

def score (k : K) (l : List T) : Int :=
  constant k + (l.map (fun i => mu i k)).sum

def allowance (k j : K) := totals j + if k = j then rank k - 1 else 0

def fits (k : K) (left : K → Nat) (i : T) : Bool :=
  decide (0 < uses i k ∧ uses i 0 ≤ left 0 ∧ uses i 1 ≤ left 1 ∧ uses i 2 ≤ left 2)

def patterns (k : K) : Nat → (K → Nat) → List (List T)
  | 0, _ => [[]]
  | n+1, left =>
    ((List.finRange 7).filter (fits k left)).flatMap (fun i =>
      (patterns k n (fun j => left j - uses i j)).map (i :: ·))

theorem in_patterns (k : K) (l : List T) (left : K → Nat)
    (present : ∀ i ∈ l, 0 < uses i k)
    (sizes : ∀ j, (l.map (fun i => uses i j)).sum ≤ left j) :
    l ∈ patterns k l.length left := by
  induction l generalizing left with
  | nil => simp [patterns]
  | cons a l ih =>
    change a :: l ∈ patterns k (l.length+1) left
    rw [patterns]
    apply List.mem_flatMap.mpr
    refine ⟨a, List.mem_filter.mpr ⟨List.mem_finRange a, ?_⟩, ?_⟩
    · have ha j := sizes j
      simp only [List.map_cons, List.sum_cons] at ha
      exact decide_eq_true ⟨present a (by simp),by have := ha 0; omega,
        by have := ha 1; omega,by have := ha 2; omega⟩
    · apply List.mem_map.mpr
      refine ⟨l,ih _ (fun i hi => present i (List.mem_cons_of_mem _ hi)) ?_,rfl⟩
      intro j
      have b := sizes j
      simp only [List.map_cons, List.sum_cons] at b
      omega

def certified (k : K) : Bool :=
  (patterns k (rank k) (allowance k)).all (fun l =>
    decide ((if 13 ≤ (l.map neighbors).sum then (1 : Int) else 0) ≤ score k l))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem certified_all : (List.finRange 3).all certified = true := by decide +kernel

theorem score_bound {k : K} {l : List T}
    (len : l.length = rank k) (present : ∀ i ∈ l, 0 < uses i k)
    (size : ∀ j, (l.map (fun i => uses i j)).sum ≤ allowance k j) :
    (if 13 ≤ (l.map neighbors).sum then (1 : Int) else 0) ≤ score k l := by
  have h := in_patterns k l (allowance k) present size
  rw [len] at h
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp certified_all k (List.mem_finRange k)) l h)


end EFL13HeavyScore21
