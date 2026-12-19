module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeGrid
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.Memo
open Bundles
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- Zero leaves an index untouched. Otherwise the cell stores one plus its mask. -/
def valid (f : ℕ → ℕ) (start : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => (x == 0 || f start + 1 == x) && valid f (start + 1) xs

theorem valid_append {f : ℕ → ℕ} {a b : List ℕ} {i : ℕ}
    (l : valid f i a = true) (r : valid f (i + a.length) b = true) :
    valid f i (a ++ b) = true := by
  induction a generalizing i with
  | nil => simpa using r
  | cons x xs ih =>
    rw [valid,Bool.and_eq_true] at l
    rw [List.cons_append,valid,Bool.and_eq_true]
    refine ⟨l.1,ih l.2 ?_⟩
    rwa [show i + 1 + xs.length = i + (x::xs).length by rw [List.length_cons]; omega]

def fetch (f : ℕ → ℕ) (start : ℕ) : List ℕ → ℕ → ℕ
  | [], k => f (start + k)
  | x :: _, 0 => if x = 0 then f start else x-1
  | _ :: xs, k+1 => fetch f (start + 1) xs k

theorem fetch_eq {f : ℕ → ℕ} {data : List ℕ} {i : ℕ} (h : valid f i data = true) (k : ℕ) :
    fetch f i data k = f (i+k) := by
  induction data generalizing i k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    rw [valid,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at h
    cases k with
    | zero =>
      rw [fetch,Nat.add_zero]
      split
      · rfl
      · omega
    | succ k =>
      rw [fetch,ih h.2,show i + 1 + k = i + (k+1) by omega]

theorem exactCache {f : ℕ → ℕ} {data : List ℕ} (h : valid f 0 data = true) :
    fetch f 0 data = f := by
  funext k
  simpa only [Nat.zero_add] using fetch_eq h k

/-- Expand a cached one-bit mask to the requested stride. -/
def spread (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => x % 2 + 2^w * spread w n (x / 2)

theorem spread_ok (w : ℕ) (xs : List Bool) :
    spread w xs.length (scatter 1 xs) = scatter w xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,spread,scatter,scatter,pow_one]
    let b := if x then (1:ℕ) else 0
    have low : b < 2 := by unfold b; split <;> decide
    have div : (b + 2 * scatter 1 xs) / 2 = scatter 1 xs := by omega
    have md : (b + 2 * scatter 1 xs) % 2 = b := by omega
    rw [div,md,ih]

def stride (w n x : ℕ) := if w = 1 then x else spread w n x

theorem stride_ok {w n : ℕ} {xs : List Bool} (len : xs.length = n) :
    stride w n (scatter 1 xs) = scatter w xs := by
  subst n
  unfold stride
  split
  · subst w; rfl
  exact spread_ok w xs

def run (flag : ℕ → Bool) (wb wc wd : ℕ) (B C D : ℕ → ℕ) (groups : List (List ℕ)) :=
  Bundles.test flag B (fun k => D k * stride wd wc (C k)) wb (wd * wc) groups

/-- Same interface for a Slim kit and for the two-word Duo board. -/
theorem sound {flag : ℕ → Bool} {wb wc wd : ℕ} {B C D b d : ℕ → ℕ}
    {c : ℕ → List Bool} {groups : List (List ℕ)}
    (len : ∀ k, (c k).length = wc) (eb : B = b)
    (ec : C = fun k => scatter 1 (c k)) (ed : D = d)
    (ok : run flag wb wc wd B C D groups = true) :
    Bundles.test flag b (fun k => d k * scatter wd (c k)) wb (wd * wc) groups = true := by
  have eq : (fun k => D k * stride wd wc (C k)) = (fun k => d k * scatter wd (c k)) := by
    funext k
    rw [ed,ec]
    exact congrArg (d k * ·) (stride_ok (len k))
  unfold run at ok
  rwa [eq,eb] at ok

end EFL13M33Three.QuadNine.OddThree.OrbitRows.Memo
