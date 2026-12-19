module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_129
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_129_0 : D9_129_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_129_1 : D9_129_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_129_2 : D9_129_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_129_3 : D9_129_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_129 : D9_129.all EFLTable.quickFinal = true := by
  simp only [D9_129, EFLTable.Tab.all, k9_129_0, k9_129_1, k9_129_2, k9_129_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
