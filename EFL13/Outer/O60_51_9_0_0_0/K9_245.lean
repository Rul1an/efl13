module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_245
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_245_0 : D9_245_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_245_1 : D9_245_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_245_2 : D9_245_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_245_3 : D9_245_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_245 : D9_245.all EFLTable.quickFinal = true := by
  simp only [D9_245, EFLTable.Tab.all, k9_245_0, k9_245_1, k9_245_2, k9_245_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
