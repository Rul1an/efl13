module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_142
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_142_0 : D9_142_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_142_1 : D9_142_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_142_2 : D9_142_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_142_3 : D9_142_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_142 : D9_142.all EFLTable.quickFinal = true := by
  simp only [D9_142, EFLTable.Tab.all, k9_142_0, k9_142_1, k9_142_2, k9_142_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
