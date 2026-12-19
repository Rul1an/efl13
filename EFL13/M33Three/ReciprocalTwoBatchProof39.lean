module
public import EFL13.M33Three.ReciprocalTwoBatchScan39
@[expose] public section
namespace EFL13M33Three.QuadNine.Mono39
open Finset LL Stripe3 EFLOuter
open EFL13Geometry (Family)
set_option maxHeartbeats 3200000
def validSlot (E : List ℕ) (s : Slot) : Bool :=
  E.contains s.1 && E.all (fun d => (s.1 &&& d == 0) || s.2.testBit d)

def validStar (E : List ℕ) (s : Star) :=
  s.1.1 != s.2.1.1 && s.1.1 != s.2.2.1 && s.2.1.1 != s.2.2.1 &&
  validSlot E s.1 && validSlot E s.2.1 && validSlot E s.2.2 &&
  (List.finRange 13).any (fun x => decide (x ∈ firstNine) && (
    s.1.1.testBit x.val && s.2.1.1.testBit x.val && s.2.2.1.testBit x.val))

theorem certifyStars {E : List ℕ} {T : Family} {Z : List Star}
    (eq : (Pairs39 T).image mask = E.toFinset)
    (pass : Z.all (validStar E) = true) : ∀ z ∈ Z, StarOK (Pairs39 T) z := by
  intro z hz
  have check := List.all_eq_true.mp pass z hz
  simp only [validStar,Bool.and_eq_true,bne_iff_ne,List.any_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,p⟩,q⟩,r⟩,x,_,hx,⟨i,j⟩,k⟩ := check
  have tip (s : Slot) (h : validSlot E s = true) (m : s.1.testBit x.val = true) :
      HasTip (Pairs39 T) s x := by
    simp only [validSlot,Bool.and_eq_true,List.contains_iff_mem] at h
    obtain ⟨e,he,eqe⟩ := mem_image.mp (eq.symm ▸ List.mem_toFinset.mpr h.1 :
      s.1 ∈ (Pairs39 T).image mask)
    rw [← eqe] at m
    refine ⟨e,he,(bit_mask _ _).mp m,eqe,?_⟩
    intro d hd meet
    have mem : mask d ∈ E := by
      apply List.mem_toFinset.mp
      rw [← eq]
      exact mem_image_of_mem mask hd
    have ok := List.all_eq_true.mp h.2 _ mem
    rw [Bool.or_eq_true,beq_iff_eq,← eqe] at ok
    apply ok.resolve_left
    intro o
    obtain ⟨y,hy,yd⟩ := not_disjoint_iff.mp meet
    exact clash o ((bit_mask _ _).mpr hy) ((bit_mask _ _).mpr yd)
  exact ⟨a,b,c,x,hx,tip _ p i,tip _ q j,tip _ r k⟩
end EFL13M33Three.QuadNine.Mono39
