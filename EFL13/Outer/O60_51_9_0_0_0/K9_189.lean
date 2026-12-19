module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_189
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_189_0 : D9_189_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_189_1 : D9_189_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_189_2 : D9_189_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_189_3 : D9_189_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_189 : D9_189.all EFLTable.quickFinal = true := by
  simp only [D9_189, EFLTable.Tab.all, k9_189_0, k9_189_1, k9_189_2, k9_189_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
