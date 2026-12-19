module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_61
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_61_0 : D7_61_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_61_1 : D7_61_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_61_2 : D7_61_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_61_3 : D7_61_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_61 : D7_61.all EFLTable.quickFinal = true := by
  simp only [D7_61, EFLTable.Tab.all, k7_61_0, k7_61_1, k7_61_2, k7_61_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
