module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_93
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_93_0 : D9_93_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_93_1 : D9_93_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_93_2 : D9_93_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_93_3 : D9_93_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_93 : D9_93.all EFLTable.quickFinal = true := by
  simp only [D9_93, EFLTable.Tab.all, k9_93_0, k9_93_1, k9_93_2, k9_93_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
