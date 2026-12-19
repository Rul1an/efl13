module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_216
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_216_0 : D9_216_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_216_1 : D9_216_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_216_2 : D9_216_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_216_3 : D9_216_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_216 : D9_216.all EFLTable.quickFinal = true := by
  simp only [D9_216, EFLTable.Tab.all, k9_216_0, k9_216_1, k9_216_2, k9_216_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
