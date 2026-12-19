module
public import EFL13.Outer.Small
public import EFL13.Outer.O57_50_6_0_1_0.D7_10
@[expose] public section
namespace EFLOuter.O57_50_6_0_1_0

theorem k7_10_0 : D7_10_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_10_1 : D7_10_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_10 : D7_10.all EFLTable.quickFinal = true := by
  simp only [D7_10, EFLTable.Tab.all, k7_10_0, k7_10_1, Bool.and_self]

end EFLOuter.O57_50_6_0_1_0
