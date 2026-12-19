module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_20
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_20_0 : D9_20_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_20_1 : D9_20_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_20_2 : D9_20_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_20_3 : D9_20_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_20 : D9_20.all EFLTable.quickFinal = true := by
  simp only [D9_20, EFLTable.Tab.all, k9_20_0, k9_20_1, k9_20_2, k9_20_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
