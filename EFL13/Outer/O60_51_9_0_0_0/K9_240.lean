module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_240
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_240_0 : D9_240_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_240_1 : D9_240_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_240_2 : D9_240_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_240_3 : D9_240_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_240 : D9_240.all EFLTable.quickFinal = true := by
  simp only [D9_240, EFLTable.Tab.all, k9_240_0, k9_240_1, k9_240_2, k9_240_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
