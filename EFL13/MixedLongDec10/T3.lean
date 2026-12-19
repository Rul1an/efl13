module
public import EFL13.MixedLongDec10.D3_0
public import EFL13.MixedLongDec10.D3_1
public import EFL13.MixedLongDec10.D3_2
public import EFL13.MixedLongDec10.D3_3
public import EFL13.MixedLongDec10.D3_4
public import EFL13.MixedLongDec10.D3_5
public import EFL13.MixedLongDec10.D3_6
@[expose] public section

namespace EFLMixedLong
open EFLOuter
def tab3 : Tab := Tab.node (Tab.node (Tab.node (d3_0)
 (d3_1))
 (Tab.node (d3_2)
 (d3_3)))
 (Tab.node (Tab.node (d3_4)
 (d3_5))
 (d3_6))
end EFLMixedLong
