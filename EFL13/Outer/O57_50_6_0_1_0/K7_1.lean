module
public import EFL13.Outer.Small
public import EFL13.Outer.O57_50_6_0_1_0.D7_1
@[expose] public section
namespace EFLOuter.O57_50_6_0_1_0

theorem k7_1_0 : D7_1_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_1_1 : D7_1_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_1 : D7_1.all EFLTable.quickFinal = true := by
  simp only [D7_1, EFLTable.Tab.all, k7_1_0, k7_1_1, Bool.and_self]

end EFLOuter.O57_50_6_0_1_0
