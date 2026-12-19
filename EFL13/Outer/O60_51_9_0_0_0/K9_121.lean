module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_121
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_121_0 : D9_121_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_121_1 : D9_121_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_121_2 : D9_121_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_121_3 : D9_121_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_121 : D9_121.all EFLTable.quickFinal = true := by
  simp only [D9_121, EFLTable.Tab.all, k9_121_0, k9_121_1, k9_121_2, k9_121_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
