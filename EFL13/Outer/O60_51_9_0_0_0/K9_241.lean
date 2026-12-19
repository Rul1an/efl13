module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_241
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_241_0 : D9_241_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_241_1 : D9_241_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_241_2 : D9_241_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_241_3 : D9_241_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_241 : D9_241.all EFLTable.quickFinal = true := by
  simp only [D9_241, EFLTable.Tab.all, k9_241_0, k9_241_1, k9_241_2, k9_241_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
