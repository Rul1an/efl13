module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_209
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_209_0 : D9_209_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_209_1 : D9_209_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_209_2 : D9_209_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_209_3 : D9_209_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_209 : D9_209.all EFLTable.quickFinal = true := by
  simp only [D9_209, EFLTable.Tab.all, k9_209_0, k9_209_1, k9_209_2, k9_209_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
