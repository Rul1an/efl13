module
public import EFL13.M33Three.ReciprocalCrowd
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10.Few
open Finset EFLOuter
open EFL13Geometry (Family)
open Outside (Rain60)
open Stripe3 (lit)
set_option maxHeartbeats 3200000

/-- The three components count at least one, two and three hits per bit. -/
def tripleScan (ink : ℕ → ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0,0,0)
  | n+1 =>
    let t := tripleScan ink n
    let x := ink n
    (t.1 ||| x, t.2.1 ||| (t.1 &&& x), t.2.2 ||| (t.2.1 &&& x))

theorem tripleScanOK (ink : ℕ → ℕ) (n k : ℕ) :
    ((tripleScan ink n).1.testBit k = true → ∃ i < n, (ink i).testBit k = true) ∧
    ((tripleScan ink n).2.1.testBit k = true →
      ∃ j < n, ∃ i < j, (ink i).testBit k = true ∧ (ink j).testBit k = true) ∧
    ((tripleScan ink n).2.2.testBit k = true →
      ∃ l < n, ∃ j < l, ∃ i < j, (ink i).testBit k = true ∧
        (ink j).testBit k = true ∧ (ink l).testBit k = true) := by
  induction n with
  | zero => simp [tripleScan]
  | succ n ih =>
    simp only [tripleScan,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
    refine ⟨?_,?_,?_⟩
    · rintro (old|new)
      · obtain ⟨i,u,h⟩ := ih.1 old
        exact ⟨i,by omega,h⟩
      exact ⟨n,by omega,new⟩
    · rintro (old|⟨a,b⟩)
      · obtain ⟨j,u,h⟩ := ih.2.1 old
        exact ⟨j,by omega,h⟩
      obtain ⟨i,u,h⟩ := ih.1 a
      exact ⟨n,by omega,i,u,h,b⟩
    rintro (old|⟨a,b⟩)
    · obtain ⟨l,u,h⟩ := ih.2.2 old
      exact ⟨l,by omega,h⟩
    obtain ⟨j,u,i,v,h,t⟩ := ih.2.1 a
    exact ⟨n,by omega,j,u,i,v,h,t,b⟩

def gaps (D : Stripe3.Board) (p : ℕ) (i : ℕ) :=
  Stripe3.full D ^^^ (Stripe3.full D &&& (p >>> (D.w*i)))

def pairSignal (D : Stripe3.Board) (r s : Rep) : ℕ :=
  let both := possible D r &&& possible D s
  if r.length + s.length ≤ 6 then both
  else both &&& (tripleScan (gaps D (Stripe3.pack D r ||| Stripe3.pack D s)) 9).2.2

variable {D : Stripe3.Board} {r s : Rep} {B C : Family} {k : ℕ}

theorem gapBound (br : B.image mask = r.toFinset) (cs : C.image mask = s.toFinset)
    (live : (Stripe3.full D).testBit k = true)
    (hit : (tripleScan (gaps D (Stripe3.pack D r ||| Stripe3.pack D s)) 9).2.2.testBit k = true)
    (g : Line → Shade) (valid : ∀ L ∈ B ∪ C, lit D k L (g L)) :
    ((B ∪ C).image g).card ≤ 6 := by
  let p := Stripe3.pack D r ||| Stripe3.pack D s
  let W := (B ∪ C).image g
  have missingBit (i : ℕ) (lo : i < 9) (h : (gaps D p i).testBit k = true) :
      (⟨i,lo⟩ : Shade) ∈ Wᶜ := by
    apply mem_compl.mpr
    intro m
    obtain ⟨L,l,e⟩ := mem_image.mp m
    have z := valid L l
    rw [e] at z
    have on : p.testBit (D.w*i+k) = true := by
      unfold p; rw [Nat.testBit_or,Bool.or_eq_true]
      rcases mem_union.mp l with u|u
      · exact Or.inl (Stripe3.packed (List.mem_toFinset.mp (br ▸ mem_image_of_mem mask u)) z)
      exact Or.inr (Stripe3.packed (List.mem_toFinset.mp (cs ▸ mem_image_of_mem mask u)) z)
    simp [gaps,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,live,on] at h
  obtain ⟨l,hl,j,hj,i,hi,a,b,c⟩ := (tripleScanOK (gaps D p) 9 k).2.2 hit
  have size : 2 < Wᶜ.card := by
    apply two_lt_card.mpr
    exact ⟨_,missingBit i (by omega) a,_,missingBit j (by omega) b,_,missingBit l hl c,
      fun eq => by have := congrArg Fin.val eq; simp only at this; omega,
      fun eq => by have := congrArg Fin.val eq; simp only at this; omega,
      fun eq => by have := congrArg Fin.val eq; simp only at this; omega⟩
  rw [card_compl,Fintype.card_fin] at size
  change W.card ≤ 6
  omega

theorem pairSignalOK (br : B.image mask = r.toFinset) (cs : C.image mask = s.toFinset)
    (hit : (pairSignal D r s).testBit k = true) :
    (Stripe3.full D).testBit k = true ∧ ∀ g : Line → Shade,
      (∀ L ∈ B ∪ C, lit D k L (g L)) →
      Rain60 g B ∧ Rain60 g C ∧ ((B ∪ C).image g).card ≤ 6 := by
  have both : (possible D r).testBit k = true ∧ (possible D s).testBit k = true := by
    unfold pairSignal at hit
    split at hit
    · simpa only [Nat.testBit_and,Bool.and_eq_true] using hit
    simp only [Nat.testBit_and,Bool.and_eq_true] at hit
    exact hit.1
  have live := (good both.1).1
  refine ⟨live,?_⟩
  intro g valid
  refine ⟨rowOK br both.1 (fun L l => valid L (mem_union_left _ l)),
    rowOK cs both.2 (fun L l => valid L (mem_union_right _ l)),?_⟩
  unfold pairSignal at hit
  split at hit
  · have hb : B.card ≤ r.length := by
      rw [← card_image_of_injective B mask_injective,br]
      exact List.toFinset_card_le _
    have hc : C.card ≤ s.length := by
      rw [← card_image_of_injective C mask_injective,cs]
      exact List.toFinset_card_le _
    exact card_image_le.trans ((card_union_le B C).trans (by omega))
  rw [Nat.testBit_and,Bool.and_eq_true] at hit
  exact gapBound br cs live hit.2 g valid

end EFL13M33Three.QuadNine.Walk10.Few
