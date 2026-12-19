module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_146
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_146_0 : D9_146_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_146_1 : D9_146_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_146_2 : D9_146_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_146_3 : D9_146_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_146 : D9_146.all EFLTable.quickFinal = true := by
  simp only [D9_146, EFLTable.Tab.all, k9_146_0, k9_146_1, k9_146_2, k9_146_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
