module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_105
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_105_0 : D9_105_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_105_1 : D9_105_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_105_2 : D9_105_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_105_3 : D9_105_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_105 : D9_105.all EFLTable.quickFinal = true := by
  simp only [D9_105, EFLTable.Tab.all, k9_105_0, k9_105_1, k9_105_2, k9_105_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
