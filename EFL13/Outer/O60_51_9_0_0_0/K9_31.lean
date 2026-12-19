module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_31
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_31_0 : D9_31_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_31_1 : D9_31_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_31_2 : D9_31_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_31_3 : D9_31_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_31 : D9_31.all EFLTable.quickFinal = true := by
  simp only [D9_31, EFLTable.Tab.all, k9_31_0, k9_31_1, k9_31_2, k9_31_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
