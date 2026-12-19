module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_16
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_16_0 : D9_16_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_16_1 : D9_16_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_16_2 : D9_16_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_16_3 : D9_16_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_16 : D9_16.all EFLTable.quickFinal = true := by
  simp only [D9_16, EFLTable.Tab.all, k9_16_0, k9_16_1, k9_16_2, k9_16_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
