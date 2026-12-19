module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_108
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_108_0 : D9_108_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_108_1 : D9_108_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_108_2 : D9_108_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_108_3 : D9_108_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_108 : D9_108.all EFLTable.quickFinal = true := by
  simp only [D9_108, EFLTable.Tab.all, k9_108_0, k9_108_1, k9_108_2, k9_108_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
