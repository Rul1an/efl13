module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_230
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_230_0 : D9_230_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_230_1 : D9_230_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_230_2 : D9_230_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_230_3 : D9_230_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_230 : D9_230.all EFLTable.quickFinal = true := by
  simp only [D9_230, EFLTable.Tab.all, k9_230_0, k9_230_1, k9_230_2, k9_230_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
