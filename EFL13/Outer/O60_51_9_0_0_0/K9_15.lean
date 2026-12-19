module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_15
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_15_0 : D9_15_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_15_1 : D9_15_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_15_2 : D9_15_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_15_3 : D9_15_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_15 : D9_15.all EFLTable.quickFinal = true := by
  simp only [D9_15, EFLTable.Tab.all, k9_15_0, k9_15_1, k9_15_2, k9_15_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
