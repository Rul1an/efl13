module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_194
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_194_0 : D9_194_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_194_1 : D9_194_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_194_2 : D9_194_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_194_3 : D9_194_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_194 : D9_194.all EFLTable.quickFinal = true := by
  simp only [D9_194, EFLTable.Tab.all, k9_194_0, k9_194_1, k9_194_2, k9_194_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
