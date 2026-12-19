module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_131
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_131_0 : D9_131_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_131_1 : D9_131_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_131_2 : D9_131_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_131_3 : D9_131_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_131 : D9_131.all EFLTable.quickFinal = true := by
  simp only [D9_131, EFLTable.Tab.all, k9_131_0, k9_131_1, k9_131_2, k9_131_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
