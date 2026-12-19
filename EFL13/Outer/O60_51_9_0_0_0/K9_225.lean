module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_225
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_225_0 : D9_225_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_225_1 : D9_225_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_225_2 : D9_225_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_225_3 : D9_225_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_225 : D9_225.all EFLTable.quickFinal = true := by
  simp only [D9_225, EFLTable.Tab.all, k9_225_0, k9_225_1, k9_225_2, k9_225_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
