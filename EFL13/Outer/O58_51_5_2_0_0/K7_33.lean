module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_33
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_33_0 : D7_33_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_33_1 : D7_33_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_33_2 : D7_33_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_33_3 : D7_33_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_33 : D7_33.all EFLTable.quickFinal = true := by
  simp only [D7_33, EFLTable.Tab.all, k7_33_0, k7_33_1, k7_33_2, k7_33_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
