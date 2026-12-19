module
public import EFL13.M33Three.ReciprocalTwoBatchMini57Bridge
@[expose] public section
namespace EFL13M33Three.QuadNine.Bundles

/-- Pack a single bit per block. The following product expands whole rectangles. -/
def scatter (w : ℕ) : List Bool → ℕ
  | [] => 0
  | b::bs => (if b then 1 else 0) + 2^w * scatter w bs

theorem rectangle {w v j i : ℕ} {l : List Bool} (fit : v < 2^w) (hi : i < w)
    (hj : j < l.length) :
    (v * scatter w l).testBit (w*j+i) = (l[j] && v.testBit i) := by
  induction l generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
    rw [scatter,Nat.mul_add,Nat.mul_left_comm v (2^w)]
    let c := v * (if b then 1 else 0)
    have lim : c < 2^w := by cases b <;> simp [c,fit,Nat.two_pow_pos]
    cases j with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add]
      have h := congrArg (fun y : ℕ => y.testBit i)
        (Nat.add_mul_mod_self_left c (2^w) (v * scatter w bs))
      rw [Nat.mod_eq_of_lt lim] at h
      rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and] at h
      refine h.trans ?_
      cases b <;> simp [c]
    | succ j =>
      change (c + 2^w * (v * scatter w bs)).testBit _ = _
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm (w*j),Nat.add_assoc,Nat.add_comm w,
        Nat.testBit_add,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt lim,Nat.zero_add]
      exact ih (by simpa using hj)

def unionBits {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | k::ks => f k ||| unionBits f ks

theorem useBit {α : Type} {f : α → ℕ} {l : List α} {i : ℕ}
    (hit : (unionBits f l).testBit i = true) :
    ∃ k ∈ l, (f k).testBit i = true := by
  induction l with
  | nil => simp [unionBits] at hit
  | cons k ks ih =>
    rw [unionBits,Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with h|h
    · exact ⟨k,List.mem_cons_self,h⟩
    obtain ⟨a,m,b⟩ := ih h
    exact ⟨a,List.mem_cons_of_mem k m,b⟩

def common (b : ℕ → ℕ) (n : ℕ) : List ℕ → ℕ
  | [] => 2^n-1
  | k::ks => b k &&& common b n ks

theorem everyBit {b : ℕ → ℕ} {l : List ℕ} {i n : ℕ}
    (h : (common b n l).testBit i = true) : ∀ k ∈ l, (b k).testBit i = true := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [common,Nat.testBit_and,Bool.and_eq_true] at h
    intro k m
    rcases List.mem_cons.mp m with rfl|u
    · exact h.1
    exact ih h.2 k u

def test (a : ℕ → Bool) (b c : ℕ → ℕ) (n m : ℕ) (groups : List (List ℕ)) :=
  (groups.all fun g => g.all a && unionBits c g == 2^m-1) &&
    unionBits (common b n) groups == 2^n-1

theorem sound {a : ℕ → Bool} {b c : ℕ → ℕ} {n m i j : ℕ} {groups : List (List ℕ)}
    (cover : test a b c n m groups = true) (hi : i < n) (hj : j < m) :
    ∃ g ∈ groups, ∃ k ∈ g, a k = true ∧ (b k).testBit i = true ∧ (c k).testBit j = true := by
  obtain ⟨ok,full⟩ := Bool.and_eq_true _ _ |>.mp cover
  have x : (unionBits (common b n) groups).testBit i = true := by
    rw [eq_of_beq full,Nat.testBit_two_pow_sub_one,decide_eq_true hi]
  obtain ⟨g,hg,h⟩ := useBit x
  have y := List.all_eq_true.mp ok g hg
  simp only [Bool.and_eq_true,beq_iff_eq] at y
  have z : (unionBits c g).testBit j = true := by
    rw [y.2,Nat.testBit_two_pow_sub_one,decide_eq_true hj]
  obtain ⟨k,mk,s⟩ := useBit z
  exact ⟨g,hg,k,mk,List.all_eq_true.mp y.1 k mk,everyBit h k mk,s⟩

end EFL13M33Three.QuadNine.Bundles
