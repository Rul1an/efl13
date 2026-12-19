module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenTriangle53R03.Core

@[expose] public section
namespace EFL13M33Three.TenTriangle53R03
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ps80 : List Plan := [plan baseLines 114 21980379230985709489943374633298313801829426201439622794247795556427945640770 102338359982209529572350890927192188927275440981284099411500952417448780272581849084806293987142565286495160943124137019915888789581250764]
theorem ps80_ok : ps80.all (valid core xs)=true := valids_of_quick (by decide +kernel)
end EFL13M33Three.TenTriangle53R03
