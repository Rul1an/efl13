module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_46
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_46_0 : D9_46_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_46_1 : D9_46_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_46_2 : D9_46_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_46_3 : D9_46_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_46 : D9_46.all EFLTable.quickFinal = true := by
  simp only [D9_46, EFLTable.Tab.all, k9_46_0, k9_46_1, k9_46_2, k9_46_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
