module
public import EFL13.Outer.Small
public import EFL13.Outer.O57_50_6_0_1_0.D7_15
@[expose] public section
namespace EFLOuter.O57_50_6_0_1_0

theorem k7_15_0 : D7_15_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_15_1 : D7_15_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_15 : D7_15.all EFLTable.quickFinal = true := by
  simp only [D7_15, EFLTable.Tab.all, k7_15_0, k7_15_1, Bool.and_self]

end EFLOuter.O57_50_6_0_1_0
