module
public import EFL13.SixCoverage0
public import EFL13.SixCoverage1
public import EFL13.SixCoverage2
public import EFL13.SixCoverage3
public import EFL13.SixCoverage4
public import EFL13.SixCoverage5
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL66

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem covered (i : Fin 54) (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[i] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[i] : EFL68.Model).lines T) =
      observed (choose r) := by
  fin_cases i
  · exact covered_0 T size ok
  · exact covered_1 T size ok
  · exact covered_2 T size ok
  · exact covered_3 T size ok
  · exact covered_4 T size ok
  · exact covered_5 T size ok
  · exact covered_6 T size ok
  · exact covered_7 T size ok
  · exact covered_8 T size ok
  · exact covered_9 T size ok
  · exact covered_10 T size ok
  · exact covered_11 T size ok
  · exact covered_12 T size ok
  · exact covered_13 T size ok
  · exact covered_14 T size ok
  · exact covered_15 T size ok
  · exact covered_16 T size ok
  · exact covered_17 T size ok
  · exact covered_18 T size ok
  · exact covered_19 T size ok
  · exact covered_20 T size ok
  · exact covered_21 T size ok
  · exact covered_22 T size ok
  · exact covered_23 T size ok
  · exact covered_24 T size ok
  · exact covered_25 T size ok
  · exact covered_26 T size ok
  · exact covered_27 T size ok
  · exact covered_28 T size ok
  · exact covered_29 T size ok
  · exact covered_30 T size ok
  · exact covered_31 T size ok
  · exact covered_32 T size ok
  · exact covered_33 T size ok
  · exact covered_34 T size ok
  · exact covered_35 T size ok
  · exact covered_36 T size ok
  · exact covered_37 T size ok
  · exact covered_38 T size ok
  · exact covered_39 T size ok
  · exact covered_40 T size ok
  · exact covered_41 T size ok
  · exact covered_42 T size ok
  · exact covered_43 T size ok
  · exact covered_44 T size ok
  · exact covered_45 T size ok
  · exact covered_46 T size ok
  · exact covered_47 T size ok
  · exact covered_48 T size ok
  · exact covered_49 T size ok
  · exact covered_50 T size ok
  · exact covered_51 T size ok
  · exact covered_52 T size ok
  · exact covered_53 T size ok

end EFL66
