module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_212
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_212_0 : D9_212_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_212_1 : D9_212_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_212_2 : D9_212_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_212_3 : D9_212_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_212 : D9_212.all EFLTable.quickFinal = true := by
  simp only [D9_212, EFLTable.Tab.all, k9_212_0, k9_212_1, k9_212_2, k9_212_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
