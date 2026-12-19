module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_61
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_61_0 : D9_61_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_61_1 : D9_61_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_61_2 : D9_61_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_61_3 : D9_61_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_61 : D9_61.all EFLTable.quickFinal = true := by
  simp only [D9_61, EFLTable.Tab.all, k9_61_0, k9_61_1, k9_61_2, k9_61_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
