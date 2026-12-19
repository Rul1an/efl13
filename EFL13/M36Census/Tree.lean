module
public import EFL13.M36Census.Order
@[expose] public section

namespace EFLM36Census
open Finset
abbrev Bits := List Bool
abbrev Matrix := List Bits

def rowBits {α : Type*} (adj : α → α → Bool) (x : α) (xs : List α) := xs.map (adj x)
def matrix {α : Type*} (adj : α → α → Bool) : List α → Matrix
  | [] => []
  | x :: xs => rowBits adj x xs :: matrix adj xs

def weight : Bits → Nat
  | [] => 0
  | b::bs => b.toNat + weight bs

def remaining {α : Type*} (adj : α → α → Bool) (xs : List α) :=
  xs.map (fun v => weight (rowBits adj v xs))

def growKeys (keys : List Nat) (bs : Bits) := List.zipWith (fun k (b : Bool) => 2*k+b.toNat) keys bs
def deduct (ds : List Nat) (bs : Bits) := List.zipWith (fun d (b : Bool) => d-b.toNat) ds bs

/-- Only neighbours with an available incidence can receive a new edge. -/
def choices : List Nat → Nat → List Bits
  | [], n => if n = 0 then [[]] else []
  | d::ds,n => (choices ds n).map (false :: ·) ++
      (if 0 < d ∧ 0 < n then (choices ds (n-1)).map (true :: ·) else [])

theorem choice_complete {α : Type*} (xs : List α) (k : α → Nat) (f : α → Bool)
    (room : ∀ x ∈ xs, f x = true → 0 < k x) :
    xs.map f ∈ choices (xs.map k) (weight (xs.map f)) := by
  induction xs with
  | nil => simp [weight,choices]
  | cons x xs ih =>
    have tail := ih (fun y m => room y (List.mem_cons_of_mem _ m))
    cases h : f x with
    | false =>
      simp only [List.map_cons,h,weight,Bool.toNat_false,Nat.zero_add,choices,List.mem_append]
      exact Or.inl (List.mem_map.mpr ⟨_,tail,rfl⟩)
    | true =>
      have dx := room x (List.mem_cons_self ..) h
      simp only [List.map_cons,h,weight,Bool.toNat_true,choices,List.mem_append]
      right
      simp only [dx,Nat.zero_lt_succ,Nat.add_comm 1, Nat.add_one_sub_one, and_self,ite_true]
      exact List.mem_map.mpr ⟨_,tail,rfl⟩

def walk : Nat → List Nat → List Nat → List Matrix
  | 0,[],[] => [[]]
  | n+1,_::ks,d::ds => if (d::ds).all (· ≤ n) then
      (choices ds d).flatMap (fun bs =>
        let next := growKeys ks bs
        if next.Pairwise (· ≥ ·) then
          (walk n next (deduct ds bs)).map (bs :: ·)
        else []) else []
  | _,_,_ => []

private theorem updated_keys {α : Type*} (A : α → α → Bool) (x : α) (k : α → Nat) (xs : List α) :
    growKeys (xs.map k) (rowBits A x xs) = xs.map (refineKey A x k) := by
  induction xs with
  | nil => rfl
  | cons y ys _ => simp [growKeys,rowBits,refineKey]

private theorem update_remaining {α : Type*} (A : α → α → Bool) (sym : ∀ x y, A x y = A y x)
    (x : α) (xs ys : List α) :
    deduct (ys.map (fun z => weight (rowBits A z (x::xs)))) (rowBits A x ys) =
      ys.map (fun z => weight (rowBits A z xs)) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    change ((weight (rowBits A y (x::xs)) - (A x y).toNat) :: _) = (_ :: _)
    congr 1
    · simp [rowBits,weight,sym x y]

private theorem weight_len (bs : Bits) : weight bs ≤ bs.length := by
  induction bs with
  | nil => decide
  | cons h t ih => cases h <;> simp [weight,Bool.toNat] <;> omega

private theorem weight_loop {α : Type*} (A : α → α → Bool) (diag : ∀ x, A x x = false)
    (z : α) (xs : List α) (mem : z ∈ xs) : weight (rowBits A z xs) < xs.length := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    have zt := weight_len (rowBits A z xs)
    change (A z x).toNat + weight (rowBits A z xs) < xs.length + 1
    rcases List.mem_cons.mp mem with rfl | m
    · rw [diag]; simp [rowBits] at zt ⊢; omega
    · have h := ih m
      have b : (A z x).toNat ≤ 1 := by cases A z x <;> decide
      omega

theorem walk_complete {α : Type*} (A : α → α → Bool) (sym : ∀ x y, A x y = A y x)
    (diag : ∀ x, A x x = false) (xs : List α) (key : α → Nat) (rank : Ranked A key xs) :
    matrix A xs ∈ walk xs.length (xs.map key) (remaining A xs) := by
  induction rank with
  | nil => simp [walk,remaining,matrix]
  | @cons x xs key top tail ih =>
    let bs := rowBits A x xs
    let ds := xs.map (fun y => weight (rowBits A y (x::xs)))
    have hd : weight (rowBits A x (x::xs)) = weight bs := by simp [bs,rowBits,weight,diag]
    have bound : (weight bs :: ds).all (· ≤ xs.length) = true := by
      apply List.all_eq_true.mpr
      intro d h
      rcases List.mem_cons.mp h with rfl | m
      · simpa [bs,rowBits] using weight_len (rowBits A x xs)
      · change d ∈ xs.map (fun v => weight (rowBits A v (x::xs))) at m
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
        exact decide_eq_true (by simpa using weight_loop A diag z (x::xs) (List.mem_cons_of_mem x hz))
    have valid : bs ∈ choices ds (weight bs) := by
      apply choice_complete
      intro y _ h
      simp [rowBits,weight,← sym x y,h]
    have sort : (growKeys (xs.map key) bs).Pairwise (· ≥ ·) := by
      rw [updated_keys]
      exact List.pairwise_map.mpr (ranked_sorted tail)
    change bs :: matrix A xs ∈ walk (xs.length+1) (key x :: xs.map key) (weight (rowBits A x (x::xs)) :: ds)
    rw [hd]
    simp only [walk,bound,ite_true]
    apply List.mem_flatMap.mpr
    refine ⟨bs,valid,?_⟩
    simp only [sort,ite_true]
    apply List.mem_map.mpr
    refine ⟨_,?_,rfl⟩
    change matrix A xs ∈ walk xs.length (growKeys (xs.map key) (rowBits A x xs))
      (deduct (xs.map (fun z => weight (rowBits A z (x::xs)))) (rowBits A x xs))
    rw [updated_keys,update_remaining A sym]
    exact ih
end EFLM36Census
