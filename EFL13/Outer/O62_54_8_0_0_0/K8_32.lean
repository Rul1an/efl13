module
public import EFL13.Outer.Small
public import EFL13.Outer.O62_54_8_0_0_0.D8_32
@[expose] public section
namespace EFLOuter.O62_54_8_0_0_0

theorem k8_32_0 : D8_32_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_32_1 : D8_32_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_32 : D8_32.all EFLTable.quickFinal = true := by
  simp only [D8_32, EFLTable.Tab.all, k8_32_0, k8_32_1, Bool.and_self]

end EFLOuter.O62_54_8_0_0_0
