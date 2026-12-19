module
public import EFL13.Outer.Small
public import EFL13.Outer.O62_54_8_0_0_0.D8_40
@[expose] public section
namespace EFLOuter.O62_54_8_0_0_0

theorem k8_40_0 : D8_40_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_40_1 : D8_40_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_40 : D8_40.all EFLTable.quickFinal = true := by
  simp only [D8_40, EFLTable.Tab.all, k8_40_0, k8_40_1, Bool.and_self]

end EFLOuter.O62_54_8_0_0_0
