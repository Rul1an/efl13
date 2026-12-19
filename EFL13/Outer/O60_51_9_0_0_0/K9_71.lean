module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_71
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_71_0 : D9_71_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_71_1 : D9_71_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_71_2 : D9_71_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_71_3 : D9_71_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_71 : D9_71.all EFLTable.quickFinal = true := by
  simp only [D9_71, EFLTable.Tab.all, k9_71_0, k9_71_1, k9_71_2, k9_71_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
