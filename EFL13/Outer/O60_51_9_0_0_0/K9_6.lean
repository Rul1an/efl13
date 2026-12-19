module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_6
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_6_0 : D9_6_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_6_1 : D9_6_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_6_2 : D9_6_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_6_3 : D9_6_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_6 : D9_6.all EFLTable.quickFinal = true := by
  simp only [D9_6, EFLTable.Tab.all, k9_6_0, k9_6_1, k9_6_2, k9_6_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
