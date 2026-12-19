module
public import EFL13.M33Three.QuartetStream
@[expose] public section
namespace EFL13M33Three.Triangle.Packed.Lanes

/-- After h rounds bit i is set exactly when a bit in [i,i+2^h) was set. -/
def spread : Nat → Nat → Nat
  | 0, x => x
  | h+1, x => let y := spread h x; y ||| (y >>> (2^h))

theorem source {h x i : Nat} (ok : (spread h x).testBit i = true) :
    ∃ k < 2^h, x.testBit (i+k) = true := by
  induction h generalizing i with
  | zero => exact ⟨0,by decide,ok⟩
  | succ h ih =>
    simp only [spread,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at ok
    rw [Nat.pow_succ]
    rcases ok with a|b
    · obtain ⟨k,hk,v⟩ := ih a
      exact ⟨k,by omega,v⟩
    · obtain ⟨k,hk,v⟩ := ih b
      exact ⟨2^h+k,by omega,by rw [show i+(2^h+k)=2^h+i+k by omega]; exact v⟩

/-- Replicate a palette mask in adjacent fields with no overlap. -/
def tile (w : Nat) : Nat → Nat → Nat
  | 0,x => x
  | h+1,x => let y := tile w h x; y ||| (y <<< (w*2^h))

private theorem tile_zero {x w : Nat} (small : x < 2^w) (h i : Nat) (large : w*2^h ≤ i) :
    (tile w h x).testBit i=false := by
  induction h generalizing i with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at large
    exact Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide) large))
  | succ h ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc] at large
    simp [tile,Nat.testBit_shiftLeft,ih i (by omega),ih (i-w*2^h) (by omega)]

theorem tile_bit {x w k : Nat} (small : x<2^w) (hk : k<w) (h d : Nat) (hd : d<2^h) :
    (tile w h x).testBit (w*d+k)=x.testBit k := by
  induction h generalizing d with
  | zero => have : d=0 := by simpa using hd
            simp [tile,this]
  | succ h ih =>
    rw [Nat.pow_succ] at hd
    by_cases low : d<2^h
    · have lt := Nat.mul_le_mul_left w low
      rw [Nat.mul_succ] at lt
      have off : ¬ w*2^h ≤ w*d+k := by omega
      simp [tile,Nat.testBit_shiftLeft,off,ih d low]
    · have large := Nat.mul_le_mul_left w (Nat.le_of_not_gt low)
      have shift : w*d+k-w*2^h=w*(d-2^h)+k := by rw [Nat.mul_sub]; omega
      have on : w*2^h ≤ w*d+k := by omega
      simp [tile,Nat.testBit_shiftLeft,on,tile_zero small h _ on,shift,ih (d-2^h) (by omega)]
end EFL13M33Three.Triangle.Packed.Lanes
