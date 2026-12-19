module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_201
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_201_0 : D8_201_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_201_1 : D8_201_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_201_2 : D8_201_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_201_3 : D8_201_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_201 : D8_201.all EFLTable.quickFinal = true := by
  simp only [D8_201, EFLTable.Tab.all, k8_201_0, k8_201_1, k8_201_2, k8_201_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
