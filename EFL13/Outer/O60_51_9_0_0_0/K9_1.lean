module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_1
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_1_0 : D9_1_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_1_1 : D9_1_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_1_2 : D9_1_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_1_3 : D9_1_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_1 : D9_1.all EFLTable.quickFinal = true := by
  simp only [D9_1, EFLTable.Tab.all, k9_1_0, k9_1_1, k9_1_2, k9_1_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
