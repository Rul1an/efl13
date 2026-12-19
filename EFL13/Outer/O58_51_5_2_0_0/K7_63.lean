module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_63
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_63_0 : D7_63_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_63_1 : D7_63_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_63_2 : D7_63_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_63_3 : D7_63_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_63 : D7_63.all EFLTable.quickFinal = true := by
  simp only [D7_63, EFLTable.Tab.all, k7_63_0, k7_63_1, k7_63_2, k7_63_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
