module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_102
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_102_0 : D9_102_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_102_1 : D9_102_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_102_2 : D9_102_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_102_3 : D9_102_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_102 : D9_102.all EFLTable.quickFinal = true := by
  simp only [D9_102, EFLTable.Tab.all, k9_102_0, k9_102_1, k9_102_2, k9_102_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
