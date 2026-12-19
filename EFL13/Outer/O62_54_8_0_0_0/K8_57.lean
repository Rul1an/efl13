module
public import EFL13.Outer.Small
public import EFL13.Outer.O62_54_8_0_0_0.D8_57
@[expose] public section
namespace EFLOuter.O62_54_8_0_0_0

theorem k8_57_0 : D8_57_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_57_1 : D8_57_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_57 : D8_57.all EFLTable.quickFinal = true := by
  simp only [D8_57, EFLTable.Tab.all, k8_57_0, k8_57_1, Bool.and_self]

end EFLOuter.O62_54_8_0_0_0
