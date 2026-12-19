module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_171
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_171_0 : D9_171_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_171_1 : D9_171_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_171_2 : D9_171_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_171_3 : D9_171_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_171 : D9_171.all EFLTable.quickFinal = true := by
  simp only [D9_171, EFLTable.Tab.all, k9_171_0, k9_171_1, k9_171_2, k9_171_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
