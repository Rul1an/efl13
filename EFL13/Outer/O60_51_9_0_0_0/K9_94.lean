module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_94
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_94_0 : D9_94_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_94_1 : D9_94_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_94_2 : D9_94_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_94_3 : D9_94_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_94 : D9_94.all EFLTable.quickFinal = true := by
  simp only [D9_94, EFLTable.Tab.all, k9_94_0, k9_94_1, k9_94_2, k9_94_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
