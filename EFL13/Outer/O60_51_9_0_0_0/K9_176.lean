module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_176
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_176_0 : D9_176_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_176_1 : D9_176_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_176_2 : D9_176_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_176_3 : D9_176_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_176 : D9_176.all EFLTable.quickFinal = true := by
  simp only [D9_176, EFLTable.Tab.all, k9_176_0, k9_176_1, k9_176_2, k9_176_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
