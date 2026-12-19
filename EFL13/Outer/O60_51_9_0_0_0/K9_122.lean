module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_122
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_122_0 : D9_122_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_122_1 : D9_122_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_122_2 : D9_122_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_122_3 : D9_122_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_122 : D9_122.all EFLTable.quickFinal = true := by
  simp only [D9_122, EFLTable.Tab.all, k9_122_0, k9_122_1, k9_122_2, k9_122_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
