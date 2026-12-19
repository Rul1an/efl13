module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_80
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_80_0 : D9_80_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_80_1 : D9_80_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_80_2 : D9_80_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_80_3 : D9_80_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_80 : D9_80.all EFLTable.quickFinal = true := by
  simp only [D9_80, EFLTable.Tab.all, k9_80_0, k9_80_1, k9_80_2, k9_80_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
