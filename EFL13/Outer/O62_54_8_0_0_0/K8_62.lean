module
public import EFL13.Outer.Small
public import EFL13.Outer.O62_54_8_0_0_0.D8_62
@[expose] public section
namespace EFLOuter.O62_54_8_0_0_0

theorem k8_62_0 : D8_62_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_62_1 : D8_62_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_62 : D8_62.all EFLTable.quickFinal = true := by
  simp only [D8_62, EFLTable.Tab.all, k8_62_0, k8_62_1, Bool.and_self]

end EFLOuter.O62_54_8_0_0_0
