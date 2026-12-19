module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_130
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_130_0 : D9_130_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_130_1 : D9_130_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_130_2 : D9_130_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_130_3 : D9_130_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_130 : D9_130.all EFLTable.quickFinal = true := by
  simp only [D9_130, EFLTable.Tab.all, k9_130_0, k9_130_1, k9_130_2, k9_130_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
