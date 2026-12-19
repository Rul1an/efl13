module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_169
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_169_0 : D9_169_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_169_1 : D9_169_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_169_2 : D9_169_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_169_3 : D9_169_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_169 : D9_169.all EFLTable.quickFinal = true := by
  simp only [D9_169, EFLTable.Tab.all, k9_169_0, k9_169_1, k9_169_2, k9_169_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
