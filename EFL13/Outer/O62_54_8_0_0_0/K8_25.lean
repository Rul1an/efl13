module
public import EFL13.Outer.Small
public import EFL13.Outer.O62_54_8_0_0_0.D8_25
@[expose] public section
namespace EFLOuter.O62_54_8_0_0_0

theorem k8_25_0 : D8_25_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_25_1 : D8_25_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_25 : D8_25.all EFLTable.quickFinal = true := by
  simp only [D8_25, EFLTable.Tab.all, k8_25_0, k8_25_1, Bool.and_self]

end EFLOuter.O62_54_8_0_0_0
