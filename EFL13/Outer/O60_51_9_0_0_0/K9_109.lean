module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_109
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_109_0 : D9_109_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_109_1 : D9_109_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_109_2 : D9_109_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_109_3 : D9_109_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_109 : D9_109.all EFLTable.quickFinal = true := by
  simp only [D9_109, EFLTable.Tab.all, k9_109_0, k9_109_1, k9_109_2, k9_109_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
