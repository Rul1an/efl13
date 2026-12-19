module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_41
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_41_0 : D9_41_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_41_1 : D9_41_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_41_2 : D9_41_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_41_3 : D9_41_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_41 : D9_41.all EFLTable.quickFinal = true := by
  simp only [D9_41, EFLTable.Tab.all, k9_41_0, k9_41_1, k9_41_2, k9_41_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
