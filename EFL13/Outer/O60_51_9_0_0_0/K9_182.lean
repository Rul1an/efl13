module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_182
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_182_0 : D9_182_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_182_1 : D9_182_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_182_2 : D9_182_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_182_3 : D9_182_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_182 : D9_182.all EFLTable.quickFinal = true := by
  simp only [D9_182, EFLTable.Tab.all, k9_182_0, k9_182_1, k9_182_2, k9_182_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
