module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_112
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_112_0 : D9_112_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_112_1 : D9_112_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_112_2 : D9_112_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_112_3 : D9_112_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_112 : D9_112.all EFLTable.quickFinal = true := by
  simp only [D9_112, EFLTable.Tab.all, k9_112_0, k9_112_1, k9_112_2, k9_112_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
