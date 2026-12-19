module
public import EFL13.Outer.Small
public import EFL13.Outer.O62_54_8_0_0_0.D8_50
@[expose] public section
namespace EFLOuter.O62_54_8_0_0_0

theorem k8_50_0 : D8_50_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_50_1 : D8_50_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_50 : D8_50.all EFLTable.quickFinal = true := by
  simp only [D8_50, EFLTable.Tab.all, k8_50_0, k8_50_1, Bool.and_self]

end EFLOuter.O62_54_8_0_0_0
