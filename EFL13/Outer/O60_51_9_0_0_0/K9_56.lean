module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_56
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_56_0 : D9_56_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_56_1 : D9_56_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_56_2 : D9_56_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_56_3 : D9_56_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_56 : D9_56.all EFLTable.quickFinal = true := by
  simp only [D9_56, EFLTable.Tab.all, k9_56_0, k9_56_1, k9_56_2, k9_56_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
