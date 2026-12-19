module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_221
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_221_0 : D9_221_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_221_1 : D9_221_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_221_2 : D9_221_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_221_3 : D9_221_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_221 : D9_221.all EFLTable.quickFinal = true := by
  simp only [D9_221, EFLTable.Tab.all, k9_221_0, k9_221_1, k9_221_2, k9_221_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
