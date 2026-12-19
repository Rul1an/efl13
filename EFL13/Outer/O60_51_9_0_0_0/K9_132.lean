module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_132
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_132_0 : D9_132_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_132_1 : D9_132_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_132_2 : D9_132_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_132_3 : D9_132_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_132 : D9_132.all EFLTable.quickFinal = true := by
  simp only [D9_132, EFLTable.Tab.all, k9_132_0, k9_132_1, k9_132_2, k9_132_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
