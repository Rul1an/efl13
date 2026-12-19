module
public import EFL13.M33Three.ReciprocalPairAll
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10.Few
open Batch Finset EFLOuter Outside
open EFL13Geometry (Family)
set_option maxHeartbeats 4800000

namespace EflAux0302
def active (w k i : ℕ) (u : Card10) : Bool :=
  u.2.testBit k && u.1.testBit (w*i+k)

/-- Bit l denotes the l-th rainbow row of Z using shade i in word k. -/
def plane (w k i : ℕ) (Z : List Card10) :=
  pack 1 (fun z => if active w k i z then 1 else 0) Z

def unionAt (p : ℕ → Bool) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (if p n then f n else 0) ||| unionAt p f n

end EflAux0302
open EflAux0302 (plane unionAt)
private theorem unionAt_hit {p : ℕ → Bool} {f : ℕ → ℕ} {l n : ℕ}
    (h : (unionAt p f n).testBit l = true) :
    ∃ i < n, p i = true ∧ (f i).testBit l = true := by
  induction n with
  | zero => simp [unionAt] at h
  | succ n ih =>
    rw [unionAt,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with t|t
    · split at t
      · exact ⟨n,by omega,by assumption,t⟩
      simp at t
    obtain ⟨i,hi,u⟩ := ih t
    exact ⟨i,by omega,u⟩

/-- Row-major matrix. Each bit certifies two rainbow rows sharing a shade in word k. -/
def rowMatrix (w k : ℕ) (Y Z : List Card10) : ℕ :=
  pack Z.length (fun y => unionAt (fun i => EflAux0302.active w k i y) (fun i => plane w k i Z) 9) Y

theorem rowMatrixOK {D : Stripe3.Board} {r s : Rep} {Y Z : List Card10}
    (hr : cardOf D r ∈ Y) (hs : cardOf D s ∈ Z) :
    ∃ j < Y.length, ∃ l < Z.length, ∀ k,
      (rowMatrix D.w k Y Z).testBit (Z.length*j+l) = true →
      (possible D r).testBit k = true ∧ (possible D s).testBit k = true ∧
        ∃ i : Shade, (Stripe3.pack D r).testBit (D.w*i.val+k) = true ∧
          (Stripe3.pack D s).testBit (D.w*i.val+k) = true := by
  obtain ⟨j,hj,b⟩ := position hr Z.length
  obtain ⟨l,hl,c⟩ := position hs 1
  refine ⟨j,hj,l,hl,?_⟩
  intro k hit
  rw [rowMatrix,b _ l hl] at hit
  obtain ⟨i,hi,hb,hc⟩ := unionAt_hit hit
  have eq (f : Card10 → ℕ) : (pack 1 f Z).testBit l = (f (cardOf D s)).testBit 0 := by
    simpa using c f 0 (by decide)
  rw [plane,eq] at hc
  have on : EflAux0302.active D.w k i (cardOf D s) = true := by
    by_contra no
    simp [no] at hc
  simp only [EflAux0302.active,cardOf,Bool.and_eq_true] at hb on
  exact ⟨hb.1,on.1,⟨i,hi⟩,hb.2,on.2⟩

theorem matrixColors {D : Stripe3.Board} {T B C : Family} {roots r s : Rep} {k : ℕ}
    (ls : Stripe3.Listed T roots) (ok : check roots D = true)
    (br : B.image mask = r.toFinset) (cs : C.image mask = s.toFinset)
    (sb : B ⊆ net firstTen T) (sc : C ⊆ net firstTen T)
    (p : (possible D r).testBit k = true ∧ (possible D s).testBit k = true ∧
      ∃ i : Shade, (Stripe3.pack D r).testBit (D.w*i.val+k) = true ∧
        (Stripe3.pack D s).testBit (D.w*i.val+k) = true) :
    ∃ g, Works firstTen T g ∧ (∀ L ∈ net firstTen T, Stripe3.lit D k L (g L)) ∧
      Rain60 g B ∧ Rain60 g C ∧ ∃ i, i ∈ B.image g ∧ i ∈ C.image g := by
  obtain ⟨pb,pc,i,ib,ic⟩ := p
  obtain ⟨g,w,f,pref⟩ := prefer ls ok (good pb).1 i
  refine ⟨g,w,f,rowOK br pb (fun _ m => f _ (sb m)),rowOK cs pc (fun _ m => f _ (sc m)),
    i,seen br pref ?_,seen cs pref ?_⟩
  · rw [touch,Nat.testBit_and,Nat.testBit_shiftRight,pb,ib]
    rfl
  · rw [touch,Nat.testBit_and,Nat.testBit_shiftRight,pc,ic]
    rfl

end EFL13M33Three.QuadNine.Walk10.Few
