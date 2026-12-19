module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_36
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_36_0 : D9_36_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_36_1 : D9_36_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_36_2 : D9_36_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_36_3 : D9_36_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_36 : D9_36.all EFLTable.quickFinal = true := by
  simp only [D9_36, EFLTable.Tab.all, k9_36_0, k9_36_1, k9_36_2, k9_36_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
