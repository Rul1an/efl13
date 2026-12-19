module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_63
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_63_0 : D9_63_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_63_1 : D9_63_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_63_2 : D9_63_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_63_3 : D9_63_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_63 : D9_63.all EFLTable.quickFinal = true := by
  simp only [D9_63, EFLTable.Tab.all, k9_63_0, k9_63_1, k9_63_2, k9_63_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
