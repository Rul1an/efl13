module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_20
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_20_0 : D7_20_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_20_1 : D7_20_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_20_2 : D7_20_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_20_3 : D7_20_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_20 : D7_20.all EFLTable.quickFinal = true := by
  simp only [D7_20, EFLTable.Tab.all, k7_20_0, k7_20_1, k7_20_2, k7_20_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
