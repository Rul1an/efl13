module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_243
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_243_0 : D9_243_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_243_1 : D9_243_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_243_2 : D9_243_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_243_3 : D9_243_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_243 : D9_243.all EFLTable.quickFinal = true := by
  simp only [D9_243, EFLTable.Tab.all, k9_243_0, k9_243_1, k9_243_2, k9_243_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
