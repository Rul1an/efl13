module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_151
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_151_0 : D9_151_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_151_1 : D9_151_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_151_2 : D9_151_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_151_3 : D9_151_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_151 : D9_151.all EFLTable.quickFinal = true := by
  simp only [D9_151, EFLTable.Tab.all, k9_151_0, k9_151_1, k9_151_2, k9_151_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
