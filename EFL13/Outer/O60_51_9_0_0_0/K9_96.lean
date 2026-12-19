module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_96
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_96_0 : D9_96_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_96_1 : D9_96_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_96_2 : D9_96_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_96_3 : D9_96_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_96 : D9_96.all EFLTable.quickFinal = true := by
  simp only [D9_96, EFLTable.Tab.all, k9_96_0, k9_96_1, k9_96_2, k9_96_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
