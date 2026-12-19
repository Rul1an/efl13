module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_118
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_118_0 : D9_118_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_118_1 : D9_118_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_118_2 : D9_118_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_118_3 : D9_118_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_118 : D9_118.all EFLTable.quickFinal = true := by
  simp only [D9_118, EFLTable.Tab.all, k9_118_0, k9_118_1, k9_118_2, k9_118_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
