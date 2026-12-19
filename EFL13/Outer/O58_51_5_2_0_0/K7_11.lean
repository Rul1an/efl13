module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_11
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_11_0 : D7_11_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_11_1 : D7_11_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_11_2 : D7_11_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_11_3 : D7_11_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_11 : D7_11.all EFLTable.quickFinal = true := by
  simp only [D7_11, EFLTable.Tab.all, k7_11_0, k7_11_1, k7_11_2, k7_11_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
