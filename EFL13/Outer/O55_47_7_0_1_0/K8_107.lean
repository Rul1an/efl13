module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_107
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_107_0 : D8_107_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_107_1 : D8_107_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_107_2 : D8_107_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_107_3 : D8_107_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_107 : D8_107.all EFLTable.quickFinal = true := by
  simp only [D8_107, EFLTable.Tab.all, k8_107_0, k8_107_1, k8_107_2, k8_107_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
