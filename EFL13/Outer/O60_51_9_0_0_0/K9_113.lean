module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_113
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_113_0 : D9_113_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_113_1 : D9_113_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_113_2 : D9_113_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_113_3 : D9_113_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_113 : D9_113.all EFLTable.quickFinal = true := by
  simp only [D9_113, EFLTable.Tab.all, k9_113_0, k9_113_1, k9_113_2, k9_113_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
