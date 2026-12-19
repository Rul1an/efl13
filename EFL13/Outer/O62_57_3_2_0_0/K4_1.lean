module
import all Mathlib.Data.List.Sort
public import EFL13.Outer.OuterFinal
public import EFL13.Outer.O62_57_3_2_0_0.D4_1
public import EFL13.Outer.O62_57_3_2_0_0.T5
@[expose] public section
namespace EFLOuter.O62_57_3_2_0_0
open EFLOuter

theorem k4_1_0 : D4_1_0.all (parentOK T5 3) = true := by decide +kernel

theorem k4_1_1 : D4_1_1.all (parentOK T5 3) = true := by decide +kernel

theorem k4_1_2 : D4_1_2.all (parentOK T5 3) = true := by decide +kernel

theorem k4_1_3 : D4_1_3.all (parentOK T5 3) = true := by decide +kernel

theorem k4_1 : D4_1.all (parentOK T5 3) = true := by
  simp only [D4_1, Tab.all, k4_1_0, k4_1_1, k4_1_2, k4_1_3, Bool.and_self]

end EFLOuter.O62_57_3_2_0_0
