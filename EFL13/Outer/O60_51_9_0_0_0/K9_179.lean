module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_179
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_179_0 : D9_179_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_179_1 : D9_179_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_179_2 : D9_179_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_179_3 : D9_179_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_179 : D9_179.all EFLTable.quickFinal = true := by
  simp only [D9_179, EFLTable.Tab.all, k9_179_0, k9_179_1, k9_179_2, k9_179_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
