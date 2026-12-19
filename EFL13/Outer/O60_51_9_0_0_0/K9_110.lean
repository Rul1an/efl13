module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_110
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_110_0 : D9_110_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_110_1 : D9_110_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_110_2 : D9_110_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_110_3 : D9_110_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_110 : D9_110.all EFLTable.quickFinal = true := by
  simp only [D9_110, EFLTable.Tab.all, k9_110_0, k9_110_1, k9_110_2, k9_110_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
