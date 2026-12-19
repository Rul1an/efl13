module
public import EFL13.MixedLongDec10.T4
public import EFL13.MixedLongDec10.K4_0
public import EFL13.MixedLongDec10.K4_1
public import EFL13.MixedLongDec10.K4_2
public import EFL13.MixedLongDec10.K4_3
public import EFL13.MixedLongDec10.K4_4
public import EFL13.MixedLongDec10.K4_5
public import EFL13.MixedLongDec10.K4_6
public import EFL13.MixedLongDec10.K4_7
public import EFL13.MixedLongDec10.K4_8
public import EFL13.MixedLongDec10.K4_9
public import EFL13.MixedLongDec10.K4_10
public import EFL13.MixedLongDec10.K4_11
@[expose] public section

namespace EFLMixedLong
open EFLOuter
theorem level4 : tab4.all (parentOK tab5 4) = true := by
  simp only [tab4, Tab.all, k4_0, k4_1, k4_2, k4_3, k4_4, k4_5, k4_6, k4_7, k4_8, k4_9, k4_10, k4_11, Bool.and_self]
end EFLMixedLong
