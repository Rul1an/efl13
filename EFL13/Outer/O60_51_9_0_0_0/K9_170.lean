module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_170
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_170_0 : D9_170_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_170_1 : D9_170_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_170_2 : D9_170_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_170_3 : D9_170_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_170 : D9_170.all EFLTable.quickFinal = true := by
  simp only [D9_170, EFLTable.Tab.all, k9_170_0, k9_170_1, k9_170_2, k9_170_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
