module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_33
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_33_0 : D9_33_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_33_1 : D9_33_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_33_2 : D9_33_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_33_3 : D9_33_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_33 : D9_33.all EFLTable.quickFinal = true := by
  simp only [D9_33, EFLTable.Tab.all, k9_33_0, k9_33_1, k9_33_2, k9_33_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
