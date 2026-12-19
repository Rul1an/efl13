module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_220
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_220_0 : D9_220_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_220_1 : D9_220_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_220_2 : D9_220_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_220_3 : D9_220_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_220 : D9_220.all EFLTable.quickFinal = true := by
  simp only [D9_220, EFLTable.Tab.all, k9_220_0, k9_220_1, k9_220_2, k9_220_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
