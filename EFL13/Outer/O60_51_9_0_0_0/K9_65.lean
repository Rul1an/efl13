module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_65
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_65_0 : D9_65_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_65_1 : D9_65_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_65_2 : D9_65_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_65_3 : D9_65_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_65 : D9_65.all EFLTable.quickFinal = true := by
  simp only [D9_65, EFLTable.Tab.all, k9_65_0, k9_65_1, k9_65_2, k9_65_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
