module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_11
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_11_0 : D9_11_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_11_1 : D9_11_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_11_2 : D9_11_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_11_3 : D9_11_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_11 : D9_11.all EFLTable.quickFinal = true := by
  simp only [D9_11, EFLTable.Tab.all, k9_11_0, k9_11_1, k9_11_2, k9_11_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
