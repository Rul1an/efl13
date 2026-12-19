module
public import EFL13.M33Three.ReciprocalTwoBatchSparsePairs
@[expose] public section
namespace EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4
open Finset LL
open Walk10.Batch (combine low high)
open EFLOuter (img)
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192

abbrev Pick := Fast × ℕ
abbrev Deck := List Pick

def plane (f : Pick → Bool) : Deck → ℕ
  | [] => 0
  | v::V => combine 1 (if f v then 1 else 0) (plane f V)

theorem readAt (f : Pick → Bool) {V : Deck} {k : ℕ} (h : k < V.length) :
    (plane f V).testBit k = f V[k] := by
  induction V generalizing k with
  | nil => simp at h
  | cons v V ih =>
    cases k with
    | zero =>
      rw [plane,Walk10.Batch.low _ _ (by decide : 0 < 1)]
      cases e : f v <;> simp [e]
    | succ k =>
      rw [List.getElem_cons_succ,plane,Nat.add_comm k,Walk10.Batch.high]
      exact ih (by simpa using h)

def ink (a : ℕ) (v : Pick) := col v.1.chip.w (img v.2 a)
def tint (V : Deck) (a i : ℕ) := plane (fun v => (ink a v).val.testBit i) V
def live (V : Deck) (a : ℕ) := tint V a 0 ||| tint V a 1 ||| tint V a 2 ||| tint V a 3
def delta (V : Deck) (a b i : ℕ) := tint V a i ^^^ tint V b i
def diff (V : Deck) (a b : ℕ) :=
  delta V a b 0 ||| delta V a b 1 ||| delta V a b 2 ||| delta V a b 3

theorem lit {V : Deck} {k a : ℕ} (h : k < V.length) (u : (live V a).testBit k = true) :
    ink a V[k] ≠ 0 := by
  intro e
  simp [live,tint,Nat.testBit_or,readAt _ h,e] at u

theorem apart {V : Deck} {k a b : ℕ} (h : k < V.length)
    (u : (diff V a b).testBit k = true) : ink a V[k] ≠ ink b V[k] := by
  intro e
  simp [diff,delta,tint,Nat.testBit_or,Nat.testBit_xor,readAt _ h,e] at u

def foldBits (f : ℕ → ℕ) (base : ℕ) : Word → ℕ
  | [] => base
  | a::r => f a &&& foldBits f base r

theorem foldOk {f : ℕ → ℕ} {base k : ℕ} {r : Word}
    (h : (foldBits f base r).testBit k = true) :
    base.testBit k = true ∧ ∀ a ∈ r, (f a).testBit k = true := by
  induction r with
  | nil => exact ⟨h,by simp⟩
  | cons a r ih =>
    rw [foldBits,Nat.testBit_and,Bool.and_eq_true] at h
    obtain ⟨x,y⟩ := ih h.2
    exact ⟨x,by simpa only [List.forall_mem_cons] using And.intro h.1 y⟩

def rainbow (V : Deck) : Word → ℕ
  | [] => 2^V.length-1
  | a::r => live V a &&& foldBits (diff V a) (rainbow V r) r

theorem paints {V : Deck} {k : ℕ} {r : Word} (h : k < V.length)
    (p : (rainbow V r).testBit k = true) :
    ∀ a ∈ r, ink a V[k] ≠ 0 ∧ ∀ b ∈ r, a = b ∨ ink a V[k] ≠ ink b V[k] := by
  induction r with
  | nil => simp
  | cons a r ih =>
    rw [rainbow,Nat.testBit_and,Bool.and_eq_true] at p
    obtain ⟨w,z⟩ := foldOk p.2
    have t := ih w
    simp only [List.forall_mem_cons]
    exact ⟨⟨lit h p.1,Or.inl trivial,fun b hb => Or.inr (apart h (z b hb))⟩,
      fun b hb => ⟨(t b hb).1,Or.inr (Ne.symm (apart h (z b hb))),(t b hb).2⟩⟩

end EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4
