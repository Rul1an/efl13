module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_68
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_68_0 : D9_68_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_68_1 : D9_68_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_68_2 : D9_68_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_68_3 : D9_68_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_68 : D9_68.all EFLTable.quickFinal = true := by
  simp only [D9_68, EFLTable.Tab.all, k9_68_0, k9_68_1, k9_68_2, k9_68_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
