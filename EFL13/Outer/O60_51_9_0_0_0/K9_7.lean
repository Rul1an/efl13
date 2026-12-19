module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_7
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_7_0 : D9_7_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_7_1 : D9_7_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_7_2 : D9_7_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_7_3 : D9_7_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_7 : D9_7.all EFLTable.quickFinal = true := by
  simp only [D9_7, EFLTable.Tab.all, k9_7_0, k9_7_1, k9_7_2, k9_7_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
