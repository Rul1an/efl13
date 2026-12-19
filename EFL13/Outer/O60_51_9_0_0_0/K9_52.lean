module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_52
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_52_0 : D9_52_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_52_1 : D9_52_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_52_2 : D9_52_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_52_3 : D9_52_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_52 : D9_52.all EFLTable.quickFinal = true := by
  simp only [D9_52, EFLTable.Tab.all, k9_52_0, k9_52_1, k9_52_2, k9_52_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
