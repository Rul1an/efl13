module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_81
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_81_0 : D8_81_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_81_1 : D8_81_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_81_2 : D8_81_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_81_3 : D8_81_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_81 : D8_81.all EFLTable.quickFinal = true := by
  simp only [D8_81, EFLTable.Tab.all, k8_81_0, k8_81_1, k8_81_2, k8_81_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
