module
public import EFL13.Outer8.AnchorAction
@[expose] public section
namespace EFLOuter8
open Finset EFLMask
theorem disjoint_digits {s : List Nat} (bound : ∀ m ∈ s, m < 256) {F : Finset LL.Line}
    (g : LL.Space F) {k : Nat → Digit} (owner : Owner F s k) {m n : Nat} (hm : m ∈ s)
    (hn : n ∈ s) (ne : m ≠ n) (nonzero : k m ≠ 0) (eq : k m = k n) : m &&& n = 0 := by
  obtain ⟨a,ma⟩ := (digit_cases (k m)).resolve_left nonzero
  have na := eq.symm.trans ma
  have ha := (hit_anchor m (k m) a).mpr (congrArg Fin.val ma)
  have hb := (hit_anchor n (k n) a).mpr (congrArg Fin.val na)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases lo : i < 8
  · let x : Pt := ⟨i,lo⟩
    have no : ¬ (m.testBit i = true ∧ n.testBit i = true) := by
      rintro ⟨mx,nx⟩
      have separate : anchor a ≠ outPoint x := fun e => (partition _).mp (anchor_in a) x e.symm
      have lines := g.eq (owner m hm).1 (owner n hn).1 separate ha ((hit_ext m _ x).mpr mx) hb ((hit_ext n _ x).mpr nx)
      have same := congrArg (cut outPoint) lines
      simp only [cut_lifted] at same
      exact ne (by simpa only [mask_decode (n := 8) (bound m hm),mask_decode (n := 8) (bound n hn)] using congrArg mask same)
    cases h : m.testBit i <;> cases j : n.testBit i <;> simp_all
  · have hle : 2^8 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((bound m hm).trans_le hle)]
    simp
end EFLOuter8
