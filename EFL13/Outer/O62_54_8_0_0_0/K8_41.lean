module
public import EFL13.Outer.Small
public import EFL13.Outer.O62_54_8_0_0_0.D8_41
@[expose] public section
namespace EFLOuter.O62_54_8_0_0_0

theorem k8_41_0 : D8_41_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_41_1 : D8_41_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_41 : D8_41.all EFLTable.quickFinal = true := by
  simp only [D8_41, EFLTable.Tab.all, k8_41_0, k8_41_1, Bool.and_self]

end EFLOuter.O62_54_8_0_0_0
