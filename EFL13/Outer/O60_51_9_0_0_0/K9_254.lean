module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_254
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_254_0 : D9_254_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_254_1 : D9_254_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_254_2 : D9_254_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_254_3 : D9_254_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_254 : D9_254.all EFLTable.quickFinal = true := by
  simp only [D9_254, EFLTable.Tab.all, k9_254_0, k9_254_1, k9_254_2, k9_254_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
