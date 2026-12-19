module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_161
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_161_0 : D9_161_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_161_1 : D9_161_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_161_2 : D9_161_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_161_3 : D9_161_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_161 : D9_161.all EFLTable.quickFinal = true := by
  simp only [D9_161, EFLTable.Tab.all, k9_161_0, k9_161_1, k9_161_2, k9_161_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
