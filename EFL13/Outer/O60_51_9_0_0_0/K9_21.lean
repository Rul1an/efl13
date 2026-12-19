module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_21
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_21_0 : D9_21_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_21_1 : D9_21_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_21_2 : D9_21_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_21_3 : D9_21_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_21 : D9_21.all EFLTable.quickFinal = true := by
  simp only [D9_21, EFLTable.Tab.all, k9_21_0, k9_21_1, k9_21_2, k9_21_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
