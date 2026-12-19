module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_82
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_82_0 : D9_82_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_82_1 : D9_82_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_82_2 : D9_82_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_82_3 : D9_82_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_82 : D9_82.all EFLTable.quickFinal = true := by
  simp only [D9_82, EFLTable.Tab.all, k9_82_0, k9_82_1, k9_82_2, k9_82_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
