module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_81
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_81_0 : D9_81_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_81_1 : D9_81_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_81_2 : D9_81_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_81_3 : D9_81_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_81 : D9_81.all EFLTable.quickFinal = true := by
  simp only [D9_81, EFLTable.Tab.all, k9_81_0, k9_81_1, k9_81_2, k9_81_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
