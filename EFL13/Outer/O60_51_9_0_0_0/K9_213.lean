module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_213
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_213_0 : D9_213_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_213_1 : D9_213_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_213_2 : D9_213_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_213_3 : D9_213_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_213 : D9_213.all EFLTable.quickFinal = true := by
  simp only [D9_213, EFLTable.Tab.all, k9_213_0, k9_213_1, k9_213_2, k9_213_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
