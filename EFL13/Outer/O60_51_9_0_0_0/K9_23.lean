module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_23
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_23_0 : D9_23_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_23_1 : D9_23_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_23_2 : D9_23_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_23_3 : D9_23_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_23 : D9_23.all EFLTable.quickFinal = true := by
  simp only [D9_23, EFLTable.Tab.all, k9_23_0, k9_23_1, k9_23_2, k9_23_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
