module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_35
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_35_0 : D9_35_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_35_1 : D9_35_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_35_2 : D9_35_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_35_3 : D9_35_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_35 : D9_35.all EFLTable.quickFinal = true := by
  simp only [D9_35, EFLTable.Tab.all, k9_35_0, k9_35_1, k9_35_2, k9_35_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
