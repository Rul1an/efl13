module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_210
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_210_0 : D9_210_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_210_1 : D9_210_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_210_2 : D9_210_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_210_3 : D9_210_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_210 : D9_210.all EFLTable.quickFinal = true := by
  simp only [D9_210, EFLTable.Tab.all, k9_210_0, k9_210_1, k9_210_2, k9_210_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
