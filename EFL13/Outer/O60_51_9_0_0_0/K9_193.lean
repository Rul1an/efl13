module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_193
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_193_0 : D9_193_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_193_1 : D9_193_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_193_2 : D9_193_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_193_3 : D9_193_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_193 : D9_193.all EFLTable.quickFinal = true := by
  simp only [D9_193, EFLTable.Tab.all, k9_193_0, k9_193_1, k9_193_2, k9_193_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
