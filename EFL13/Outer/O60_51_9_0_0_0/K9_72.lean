module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_72
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_72_0 : D9_72_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_72_1 : D9_72_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_72_2 : D9_72_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_72_3 : D9_72_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_72 : D9_72.all EFLTable.quickFinal = true := by
  simp only [D9_72, EFLTable.Tab.all, k9_72_0, k9_72_1, k9_72_2, k9_72_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
