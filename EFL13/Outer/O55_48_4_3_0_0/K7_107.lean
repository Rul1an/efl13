module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_48_4_3_0_0.D7_107
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k7_107_0 : D7_107_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_107_1 : D7_107_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_107 : D7_107.all EFLTable.quickFinal = true := by
  simp only [D7_107, EFLTable.Tab.all, k7_107_0, k7_107_1, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
