module
@[expose] public section
namespace EFL13M33Three.Cross

def pack (b : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => 2^(b+1) * pack b ys + y

def repeatBit (b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2^(b+1) * repeatBit b n + 1

def accept (b n x w : Nat) : Bool :=
  let one := repeatBit b n
  let high := one * 2^b
  let low := one * (2^b - 1)
  ((((one * x) &&& w) + low) &&& high) == high

theorem band {b u v : Nat} (a c : Nat) (hu : u < 2^b) (hv : v < 2^b) :
    ((2^b*a+u) &&& (2^b*c+v)) = 2^b * (a &&& c) + (u &&& v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_two_pow_mul_add _ hu,Nat.testBit_two_pow_mul_add _ hv,
      Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow u hv)]
  split <;> simp only [Nat.testBit_and]

theorem repeatStep (b k n : Nat) :
    repeatBit b (n+1)*k = 2^(b+1)*(repeatBit b n*k)+k := by
  rw [repeatBit,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]

theorem step {b x y : Nat} {ys : List Nat}
    (hx : x < 2^b) (hy : y < 2^(b+1))
    (ok : accept b (y::ys).length x (pack b (y::ys))) :
    x &&& y ≠ 0 ∧ accept b ys.length x (pack b ys) := by
  have pos := Nat.two_pow_pos b
  have e : 2^(b+1) = 2^b*2 := Nat.pow_succ _ _
  have mid : 2^b < 2^(b+1) := by omega
  have guard : (x &&& y)+(2^b-1) < 2^(b+1) := by
    have := Nat.and_le_left (n:=x) (m:=y)
    omega
  simp only [accept,beq_iff_eq,List.length_cons,pack,repeatStep] at ok
  rw [band _ _ (Nat.lt_trans hx mid) hy,Nat.add_add_add_comm,← Nat.mul_add,band _ _ guard mid] at ok
  have small := Nat.and_lt_two_pow ((x &&& y)+(2^b-1)) mid
  have lo := congrArg (· % 2^(b+1)) ok
  have up := congrArg (· / 2^(b+1)) ok
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt mid] at lo
  simp only [Nat.mul_add_div (Nat.two_pow_pos _),Nat.div_eq_of_lt small,Nat.div_eq_of_lt mid,
    Nat.add_zero] at up
  refine ⟨?_,by simpa only [accept,beq_iff_eq] using up⟩
  intro zero
  have le := Nat.and_le_left (n:=(x &&& y)+(2^b-1)) (m:=2^b)
  omega

theorem sound {b x : Nat} {ys : List Nat} (hx : x < 2^b)
    (hy : ∀ y ∈ ys, y < 2^(b+1)) (ok : accept b ys.length x (pack b ys)) :
    ∀ y ∈ ys, x &&& y ≠ 0 := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨head,tail⟩ := step hx (hy y List.mem_cons_self) ok
    intro z m
    rcases List.mem_cons.mp m with rfl|h
    · exact head
    exact ih (fun q j => hy _ (List.mem_cons.mpr (.inr j))) tail _ h

def crossCheck (b : Nat) (xs : List Nat) (ys : List (List Nat)) : Bool :=
  (ys.all fun row => row.all (fun y => decide (y < 2^(b+1)))) &&
  (xs.all fun x => decide (x < 2^b) && ys.all fun row => accept b row.length x (pack b row))

theorem crossSound {b : Nat} {xs : List Nat} {ys : List (List Nat)}
    (ok : crossCheck b xs ys) {x y : Nat} (m : x ∈ xs) (n : y ∈ ys.flatten) :
    x &&& y ≠ 0 := by
  obtain ⟨row,r,j⟩ := List.mem_flatten.mp n
  obtain ⟨bound,t⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hx,h⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp t x m)
  have hy : ∀ i ∈ row, i < 2^(b+1) :=
    fun i u => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp bound row r) i u)
  exact sound (of_decide_eq_true hx) hy (List.all_eq_true.mp h row r) y j

end EFL13M33Three.Cross
