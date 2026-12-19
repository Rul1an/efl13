module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_207
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_207_0 : D9_207_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_207_1 : D9_207_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_207_2 : D9_207_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_207_3 : D9_207_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_207 : D9_207.all EFLTable.quickFinal = true := by
  simp only [D9_207, EFLTable.Tab.all, k9_207_0, k9_207_1, k9_207_2, k9_207_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
