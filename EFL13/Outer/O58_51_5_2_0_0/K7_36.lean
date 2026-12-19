module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_36
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_36_0 : D7_36_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_36_1 : D7_36_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_36_2 : D7_36_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_36_3 : D7_36_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_36 : D7_36.all EFLTable.quickFinal = true := by
  simp only [D7_36, EFLTable.Tab.all, k7_36_0, k7_36_1, k7_36_2, k7_36_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
