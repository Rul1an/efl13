module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_85
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_85_0 : D9_85_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_85_1 : D9_85_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_85_2 : D9_85_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_85_3 : D9_85_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_85 : D9_85.all EFLTable.quickFinal = true := by
  simp only [D9_85, EFLTable.Tab.all, k9_85_0, k9_85_1, k9_85_2, k9_85_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
