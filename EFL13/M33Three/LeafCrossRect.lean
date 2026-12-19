module
public import EFL13.M33Three.LeafCrossGrid
@[expose] public section
namespace EFL13M33Three.Cross.Grid

def blocks : Nat → List Nat → List (List Nat)
  | 0, xs => [xs]
  | _+1, [] => []
  | k+1, x::xs => (x :: xs.take 31) :: blocks k (xs.drop 31)

theorem unblock (k : Nat) (xs : List Nat) : (blocks k xs).flatten = xs := by
  induction k generalizing xs with
  | zero => simp [blocks]
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [blocks,List.flatten_cons,ih,List.cons_append,List.take_append_drop]

def rect (n : Nat) (xs ys : List Nat) :=
  (ys.all fun y => decide (y < 2^(2*n))) &&
  crossCheck (2*n) xs ((blocks 70 ys).map (List.map (turn n)))

theorem rectSound {n : Nat} {xs ys : List Nat} (ok : rect n xs ys)
    {x y : Nat} (m : x ∈ xs) (j : y ∈ ys) : Joint n x y := by
  obtain ⟨hb,r⟩ := Bool.and_eq_true_iff.mp ok
  have sm : x < 2^(2*n) :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp r).2 x m)).1
  apply switch sm (of_decide_eq_true (List.all_eq_true.mp hb y j))
  apply crossSound r m
  rw [← unblock 70 ys] at j
  obtain ⟨a,t,u⟩ := List.mem_flatten.mp j
  exact List.mem_flatten.mpr ⟨a.map (turn n),List.mem_map.mpr ⟨a,t,rfl⟩,
    List.mem_map.mpr ⟨y,u,rfl⟩⟩

def rowList (c : Nat → Tint) (edges : List Nat) (k : Nat) :=
  (select k 0 edges).map (side c)

def masksFor (n : Nat) (c : Nat → Tint) (edges : List Nat) (k : Nat) :=
  (rowList c edges k).map (Sides.mask n)

def Cleared (l r : Nat) (base edges : List Nat) : Prop :=
  ∃ (n : Nat) (c : Nat → Tint), ∀ x ∈ rowList c edges l, ∀ y ∈ rowList c edges r,
    ∃ i < n, ∃ f : Bool, x.ok i f ∧ y.ok i (!f) ∧ ∀ p ∈ views c base, PointGood i p

theorem clear {n l r : Nat} {base edges : List Nat} (c : Nat → Tint)
    (test : rect n (masksFor n c edges l) (masksFor n c edges r))
    (ok : (views c base).all (pointTest n)) : Cleared l r base edges := by
  refine ⟨n,c,?_⟩
  intro x hx y hy
  exact atPoints ok (served (rectSound test (List.mem_map.mpr ⟨x,hx,rfl⟩)
    (List.mem_map.mpr ⟨y,hy,rfl⟩)))

end EFL13M33Three.Cross.Grid
