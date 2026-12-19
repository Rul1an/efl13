module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_8
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_8_0 : D9_8_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_8_1 : D9_8_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_8_2 : D9_8_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_8_3 : D9_8_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_8 : D9_8.all EFLTable.quickFinal = true := by
  simp only [D9_8, EFLTable.Tab.all, k9_8_0, k9_8_1, k9_8_2, k9_8_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
