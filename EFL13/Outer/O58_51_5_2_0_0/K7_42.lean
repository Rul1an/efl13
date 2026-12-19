module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_42
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_42_0 : D7_42_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_42_1 : D7_42_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_42_2 : D7_42_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_42_3 : D7_42_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_42 : D7_42.all EFLTable.quickFinal = true := by
  simp only [D7_42, EFLTable.Tab.all, k7_42_0, k7_42_1, k7_42_2, k7_42_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
