module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_164
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_164_0 : D9_164_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_164_1 : D9_164_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_164_2 : D9_164_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_164_3 : D9_164_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_164 : D9_164.all EFLTable.quickFinal = true := by
  simp only [D9_164, EFLTable.Tab.all, k9_164_0, k9_164_1, k9_164_2, k9_164_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
