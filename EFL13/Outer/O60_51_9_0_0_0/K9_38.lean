module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_38
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_38_0 : D9_38_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_38_1 : D9_38_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_38_2 : D9_38_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_38_3 : D9_38_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_38 : D9_38.all EFLTable.quickFinal = true := by
  simp only [D9_38, EFLTable.Tab.all, k9_38_0, k9_38_1, k9_38_2, k9_38_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
