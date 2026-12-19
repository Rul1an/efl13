module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_165
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_165_0 : D9_165_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_165_1 : D9_165_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_165_2 : D9_165_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_165_3 : D9_165_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_165 : D9_165.all EFLTable.quickFinal = true := by
  simp only [D9_165, EFLTable.Tab.all, k9_165_0, k9_165_1, k9_165_2, k9_165_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
