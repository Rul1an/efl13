module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_101
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_101_0 : D9_101_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_101_1 : D9_101_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_101_2 : D9_101_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_101_3 : D9_101_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_101 : D9_101.all EFLTable.quickFinal = true := by
  simp only [D9_101, EFLTable.Tab.all, k9_101_0, k9_101_1, k9_101_2, k9_101_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
