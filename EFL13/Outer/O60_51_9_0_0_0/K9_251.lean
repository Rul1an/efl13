module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_251
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_251_0 : D9_251_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_251_1 : D9_251_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_251_2 : D9_251_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_251_3 : D9_251_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_251 : D9_251.all EFLTable.quickFinal = true := by
  simp only [D9_251, EFLTable.Tab.all, k9_251_0, k9_251_1, k9_251_2, k9_251_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
