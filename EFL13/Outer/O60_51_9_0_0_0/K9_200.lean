module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_200
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_200_0 : D9_200_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_200_1 : D9_200_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_200_2 : D9_200_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_200_3 : D9_200_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_200 : D9_200.all EFLTable.quickFinal = true := by
  simp only [D9_200, EFLTable.Tab.all, k9_200_0, k9_200_1, k9_200_2, k9_200_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
