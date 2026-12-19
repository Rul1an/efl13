module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_49
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_49_0 : D9_49_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_49_1 : D9_49_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_49_2 : D9_49_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_49_3 : D9_49_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_49 : D9_49.all EFLTable.quickFinal = true := by
  simp only [D9_49, EFLTable.Tab.all, k9_49_0, k9_49_1, k9_49_2, k9_49_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
