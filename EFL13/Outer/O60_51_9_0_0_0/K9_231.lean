module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_231
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_231_0 : D9_231_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_231_1 : D9_231_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_231_2 : D9_231_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_231_3 : D9_231_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_231 : D9_231.all EFLTable.quickFinal = true := by
  simp only [D9_231, EFLTable.Tab.all, k9_231_0, k9_231_1, k9_231_2, k9_231_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
