module
import all Mathlib.Data.List.Sort
public import EFL13.Outer.OuterFinal
public import EFL13.Outer.O57_51_3_3_0_0.D5_4
public import EFL13.Outer.O57_51_3_3_0_0.T6
@[expose] public section
namespace EFLOuter.O57_51_3_3_0_0
open EFLOuter

theorem k5_4_0 : D5_4_0.all (parentOK T6 3) = true := by decide +kernel

theorem k5_4_1 : D5_4_1.all (parentOK T6 3) = true := by decide +kernel

theorem k5_4_2 : D5_4_2.all (parentOK T6 3) = true := by decide +kernel

theorem k5_4_3 : D5_4_3.all (parentOK T6 3) = true := by decide +kernel

theorem k5_4 : D5_4.all (parentOK T6 3) = true := by
  simp only [D5_4, Tab.all, k5_4_0, k5_4_1, k5_4_2, k5_4_3, Bool.and_self]

end EFLOuter.O57_51_3_3_0_0
