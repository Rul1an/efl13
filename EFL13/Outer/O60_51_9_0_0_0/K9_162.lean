module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_162
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_162_0 : D9_162_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_162_1 : D9_162_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_162_2 : D9_162_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_162_3 : D9_162_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_162 : D9_162.all EFLTable.quickFinal = true := by
  simp only [D9_162, EFLTable.Tab.all, k9_162_0, k9_162_1, k9_162_2, k9_162_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
