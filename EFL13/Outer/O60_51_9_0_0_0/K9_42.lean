module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_42
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_42_0 : D9_42_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_42_1 : D9_42_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_42_2 : D9_42_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_42_3 : D9_42_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_42 : D9_42.all EFLTable.quickFinal = true := by
  simp only [D9_42, EFLTable.Tab.all, k9_42_0, k9_42_1, k9_42_2, k9_42_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
