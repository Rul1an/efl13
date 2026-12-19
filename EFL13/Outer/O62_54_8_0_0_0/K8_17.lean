module
public import EFL13.Outer.Small
public import EFL13.Outer.O62_54_8_0_0_0.D8_17
@[expose] public section
namespace EFLOuter.O62_54_8_0_0_0

theorem k8_17_0 : D8_17_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_17_1 : D8_17_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_17 : D8_17.all EFLTable.quickFinal = true := by
  simp only [D8_17, EFLTable.Tab.all, k8_17_0, k8_17_1, Bool.and_self]

end EFLOuter.O62_54_8_0_0_0
