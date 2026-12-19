module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_60
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_60_0 : D9_60_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_60_1 : D9_60_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_60_2 : D9_60_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_60_3 : D9_60_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_60 : D9_60.all EFLTable.quickFinal = true := by
  simp only [D9_60, EFLTable.Tab.all, k9_60_0, k9_60_1, k9_60_2, k9_60_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
