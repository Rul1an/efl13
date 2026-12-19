module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_107
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_107_0 : D9_107_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_107_1 : D9_107_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_107_2 : D9_107_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_107_3 : D9_107_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_107 : D9_107.all EFLTable.quickFinal = true := by
  simp only [D9_107, EFLTable.Tab.all, k9_107_0, k9_107_1, k9_107_2, k9_107_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
