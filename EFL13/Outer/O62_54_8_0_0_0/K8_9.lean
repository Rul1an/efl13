module
public import EFL13.Outer.Small
public import EFL13.Outer.O62_54_8_0_0_0.D8_9
@[expose] public section
namespace EFLOuter.O62_54_8_0_0_0

theorem k8_9_0 : D8_9_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_9_1 : D8_9_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_9 : D8_9.all EFLTable.quickFinal = true := by
  simp only [D8_9, EFLTable.Tab.all, k8_9_0, k8_9_1, Bool.and_self]

end EFLOuter.O62_54_8_0_0_0
