module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_18
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_18_0 : D9_18_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_18_1 : D9_18_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_18_2 : D9_18_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_18_3 : D9_18_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_18 : D9_18.all EFLTable.quickFinal = true := by
  simp only [D9_18, EFLTable.Tab.all, k9_18_0, k9_18_1, k9_18_2, k9_18_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
