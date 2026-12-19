module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_43
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_43_0 : D9_43_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_43_1 : D9_43_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_43_2 : D9_43_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_43_3 : D9_43_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_43 : D9_43.all EFLTable.quickFinal = true := by
  simp only [D9_43, EFLTable.Tab.all, k9_43_0, k9_43_1, k9_43_2, k9_43_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
