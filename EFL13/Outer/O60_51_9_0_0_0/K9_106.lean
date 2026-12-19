module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_106
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_106_0 : D9_106_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_106_1 : D9_106_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_106_2 : D9_106_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_106_3 : D9_106_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_106 : D9_106.all EFLTable.quickFinal = true := by
  simp only [D9_106, EFLTable.Tab.all, k9_106_0, k9_106_1, k9_106_2, k9_106_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
