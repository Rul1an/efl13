module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_217
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_217_0 : D9_217_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_217_1 : D9_217_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_217_2 : D9_217_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_217_3 : D9_217_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_217 : D9_217.all EFLTable.quickFinal = true := by
  simp only [D9_217, EFLTable.Tab.all, k9_217_0, k9_217_1, k9_217_2, k9_217_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
