module
public import EFL13.Outer.Small
public import EFL13.Outer.O62_54_8_0_0_0.D8_38
@[expose] public section
namespace EFLOuter.O62_54_8_0_0_0

theorem k8_38_0 : D8_38_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_38_1 : D8_38_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_38 : D8_38.all EFLTable.quickFinal = true := by
  simp only [D8_38, EFLTable.Tab.all, k8_38_0, k8_38_1, Bool.and_self]

end EFLOuter.O62_54_8_0_0_0
