module
public import EFL13.Outer.Small
public import EFL13.Outer.O57_50_6_0_1_0.D7_29
@[expose] public section
namespace EFLOuter.O57_50_6_0_1_0

theorem k7_29_0 : D7_29_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_29_1 : D7_29_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_29 : D7_29.all EFLTable.quickFinal = true := by
  simp only [D7_29, EFLTable.Tab.all, k7_29_0, k7_29_1, Bool.and_self]

end EFLOuter.O57_50_6_0_1_0
