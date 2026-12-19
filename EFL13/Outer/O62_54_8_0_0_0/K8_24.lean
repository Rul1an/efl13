module
public import EFL13.Outer.Small
public import EFL13.Outer.O62_54_8_0_0_0.D8_24
@[expose] public section
namespace EFLOuter.O62_54_8_0_0_0

theorem k8_24_0 : D8_24_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_24_1 : D8_24_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_24 : D8_24.all EFLTable.quickFinal = true := by
  simp only [D8_24, EFLTable.Tab.all, k8_24_0, k8_24_1, Bool.and_self]

end EFLOuter.O62_54_8_0_0_0
