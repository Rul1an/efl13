module
public import EFL13.Outer.Small
public import EFL13.Outer.O61_54_6_1_0_0.D7_19
@[expose] public section
namespace EFLOuter.O61_54_6_1_0_0

theorem k7_19_0 : D7_19_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_19_1 : D7_19_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_19_2 : D7_19_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_19_3 : D7_19_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_19 : D7_19.all EFLTable.quickFinal = true := by
  simp only [D7_19, EFLTable.Tab.all, k7_19_0, k7_19_1, k7_19_2, k7_19_3, Bool.and_self]

end EFLOuter.O61_54_6_1_0_0
