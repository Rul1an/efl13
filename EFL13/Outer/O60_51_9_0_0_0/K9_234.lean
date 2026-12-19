module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_234
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_234_0 : D9_234_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_234_1 : D9_234_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_234_2 : D9_234_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_234_3 : D9_234_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_234 : D9_234.all EFLTable.quickFinal = true := by
  simp only [D9_234, EFLTable.Tab.all, k9_234_0, k9_234_1, k9_234_2, k9_234_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
