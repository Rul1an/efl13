module
public import EFL13.Outer.O55_50_2_2_1_0.T0
public import EFL13.Outer.O55_50_2_2_1_0.T1
public import EFL13.Outer.O55_50_2_2_1_0.T2
public import EFL13.Outer.O55_50_2_2_1_0.T3
public import EFL13.Outer.O55_50_2_2_1_0.K0_0
public import EFL13.Outer.O55_50_2_2_1_0.K1_0
public import EFL13.Outer.O55_50_2_2_1_0.K2_0
public import EFL13.MixedLongDec10.Level3
public import EFL13.MixedLongDec10.Level4
@[expose] public section

namespace EFLMixedLong
open EFLOuter
private def sameCodes : Tab → Tab → Bool
  | .leaf c _, .leaf d _ => c == d
  | .node a b, .node x y => sameCodes a x && sameCodes b y
  | _, _ => false

private theorem sameCodes_get {a b : Tab} (h : sameCodes a b = true) :
    ∀ j, a.get j = b.get j := by
  induction a generalizing b with
  | leaf c data =>
    cases b with
    | leaf d payload => exact fun _ => beq_iff_eq.mp h
    | node l r => simp [sameCodes] at h
  | node l r ihL ihR =>
    cases b with
    | leaf d payload => simp [sameCodes] at h
    | node x y =>
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
      intro j
      simp only [Tab.get,ihL hl _,ihR hr _]

private theorem parentOK_eq {a b : Tab} (h : ∀ j, a.get j = b.get j) (len : Nat) :
    parentOK a len = parentOK b len := by
  have eq : linkOK a = linkOK b := by
    funext rep S link
    simp only [linkOK,h]
  funext code links
  simp only [parentOK,eq]

private theorem same3 : sameCodes EFLOuter.O55_50_2_2_1_0.T3 tab3 = true := by decide +kernel

def tables : Nat → Tab
  | 0 => EFLOuter.O55_50_2_2_1_0.T0
  | 1 => EFLOuter.O55_50_2_2_1_0.T1
  | 2 => EFLOuter.O55_50_2_2_1_0.T2
  | 3 => tab3
  | 4 => tab4
  | _ => tab5

theorem root : Tab.Mem 0 (tables 0) := rfl
private theorem l2 : (tables 2).all (parentOK (tables 3) 4) = true := by
  have h := EFLOuter.O55_50_2_2_1_0.k2_0
  rw [parentOK_eq (sameCodes_get same3) 4] at h
  exact h
theorem levels3 : ∀ i (h : i < 4), (tables i).all (parentOK (tables (i+1)) ((5 :: List.replicate 3 4)[i])) = true := by
  intro i h
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · exact EFLOuter.O55_50_2_2_1_0.k0_0
  · exact EFLOuter.O55_50_2_2_1_0.k1_0
  · exact l2
  · exact level3
theorem levels4 : ∀ i (h : i < 5), (tables i).all (parentOK (tables (i+1)) ((5 :: List.replicate 4 4)[i])) = true := by
  intro i h
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
  · exact EFLOuter.O55_50_2_2_1_0.k0_0
  · exact EFLOuter.O55_50_2_2_1_0.k1_0
  · exact l2
  · exact level3
  · exact level4

end EFLMixedLong
