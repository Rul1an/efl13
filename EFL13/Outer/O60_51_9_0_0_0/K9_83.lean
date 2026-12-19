module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_83
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_83_0 : D9_83_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_83_1 : D9_83_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_83_2 : D9_83_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_83_3 : D9_83_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_83 : D9_83.all EFLTable.quickFinal = true := by
  simp only [D9_83, EFLTable.Tab.all, k9_83_0, k9_83_1, k9_83_2, k9_83_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
