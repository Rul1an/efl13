module
public import EFL13.M33Three.PairDerivation
@[expose] public section
namespace EFLPairDerivation
open EFLPaintedLeaf
def through (x y a : Nat) := a.testBit x && a.testBit y
def allowed (ms ls : List Nat) (a : Nat) := ls.contains a || !(ms.all fun m => keep m a)
theorem branches_of_slot {ms ls slot : List Nat} {x y : Nat}
    (table : (EFLTree.shortMasks 13).filter (through x y) = slot)
    (check : decide (x < 13 ∧ y < 13 ∧ x ≠ y) && bounded ms &&
      ms.all (fun a => !through x y a || allowed ms ls a) && slot.all (allowed ms ls) = true) :
    branches ms x y ls = true := by
  simp only [Bool.and_eq_true] at check
  obtain ⟨⟨⟨hxy, hb⟩, hm⟩, hs⟩ := check
  simp only [branches, Bool.and_eq_true, hxy, hb, true_and, List.all_eq_true]
  intro a ha
  by_cases hx : a.testBit x = true
  · by_cases hy : a.testBit y = true
    · have h : through x y a = true := by simp [through,hx,hy]
      have ok : allowed ms ls a = true := by
        rcases List.mem_append.mp ha with hm' | hs'
        · simpa only [h, Bool.not_true, Bool.false_or] using List.all_eq_true.mp hm a hm'
        · apply List.all_eq_true.mp hs a
          rw [← table]
          exact List.mem_filter.mpr ⟨hs', h⟩
      simpa [allowed,hx,hy] using ok
    · simp [hy]
  · simp [hx]
end EFLPairDerivation
