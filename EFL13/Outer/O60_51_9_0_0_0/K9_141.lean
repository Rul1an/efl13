module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_141
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_141_0 : D9_141_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_141_1 : D9_141_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_141_2 : D9_141_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_141_3 : D9_141_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_141 : D9_141.all EFLTable.quickFinal = true := by
  simp only [D9_141, EFLTable.Tab.all, k9_141_0, k9_141_1, k9_141_2, k9_141_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
