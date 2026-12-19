module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_208
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_208_0 : D9_208_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_208_1 : D9_208_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_208_2 : D9_208_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_208_3 : D9_208_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_208 : D9_208.all EFLTable.quickFinal = true := by
  simp only [D9_208, EFLTable.Tab.all, k9_208_0, k9_208_1, k9_208_2, k9_208_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
