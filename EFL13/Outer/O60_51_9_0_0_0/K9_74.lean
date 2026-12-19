module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_74
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_74_0 : D9_74_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_74_1 : D9_74_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_74_2 : D9_74_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_74_3 : D9_74_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_74 : D9_74.all EFLTable.quickFinal = true := by
  simp only [D9_74, EFLTable.Tab.all, k9_74_0, k9_74_1, k9_74_2, k9_74_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
