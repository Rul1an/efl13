module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_3
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_3_0 : D9_3_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_3_1 : D9_3_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_3_2 : D9_3_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_3_3 : D9_3_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_3 : D9_3.all EFLTable.quickFinal = true := by
  simp only [D9_3, EFLTable.Tab.all, k9_3_0, k9_3_1, k9_3_2, k9_3_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
