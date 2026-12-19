module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_239
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_239_0 : D9_239_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_239_1 : D9_239_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_239_2 : D9_239_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_239_3 : D9_239_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_239 : D9_239.all EFLTable.quickFinal = true := by
  simp only [D9_239, EFLTable.Tab.all, k9_239_0, k9_239_1, k9_239_2, k9_239_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
