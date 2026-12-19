module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_40
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_40_0 : D9_40_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_40_1 : D9_40_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_40_2 : D9_40_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_40_3 : D9_40_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_40 : D9_40.all EFLTable.quickFinal = true := by
  simp only [D9_40, EFLTable.Tab.all, k9_40_0, k9_40_1, k9_40_2, k9_40_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
