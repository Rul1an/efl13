module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_125
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_125_0 : D9_125_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_125_1 : D9_125_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_125_2 : D9_125_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_125_3 : D9_125_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_125 : D9_125.all EFLTable.quickFinal = true := by
  simp only [D9_125, EFLTable.Tab.all, k9_125_0, k9_125_1, k9_125_2, k9_125_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
