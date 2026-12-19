module
public import EFL13.MixedLongDec10.T3
public import EFL13.MixedLongDec10.K3_0
public import EFL13.MixedLongDec10.K3_1
public import EFL13.MixedLongDec10.K3_2
public import EFL13.MixedLongDec10.K3_3
public import EFL13.MixedLongDec10.K3_4
public import EFL13.MixedLongDec10.K3_5
public import EFL13.MixedLongDec10.K3_6
@[expose] public section

namespace EFLMixedLong
open EFLOuter
theorem level3 : tab3.all (parentOK tab4 4) = true := by
  simp only [tab3, Tab.all, k3_0, k3_1, k3_2, k3_3, k3_4, k3_5, k3_6, Bool.and_self]
end EFLMixedLong
