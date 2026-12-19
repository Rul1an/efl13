module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_76
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_76_0 : D9_76_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_76_1 : D9_76_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_76_2 : D9_76_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_76_3 : D9_76_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_76 : D9_76.all EFLTable.quickFinal = true := by
  simp only [D9_76, EFLTable.Tab.all, k9_76_0, k9_76_1, k9_76_2, k9_76_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
