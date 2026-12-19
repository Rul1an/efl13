module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_34
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_34_0 : D9_34_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_34_1 : D9_34_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_34_2 : D9_34_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_34_3 : D9_34_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_34 : D9_34.all EFLTable.quickFinal = true := by
  simp only [D9_34, EFLTable.Tab.all, k9_34_0, k9_34_1, k9_34_2, k9_34_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
