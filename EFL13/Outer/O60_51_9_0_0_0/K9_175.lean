module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_175
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_175_0 : D9_175_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_175_1 : D9_175_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_175_2 : D9_175_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_175_3 : D9_175_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_175 : D9_175.all EFLTable.quickFinal = true := by
  simp only [D9_175, EFLTable.Tab.all, k9_175_0, k9_175_1, k9_175_2, k9_175_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
