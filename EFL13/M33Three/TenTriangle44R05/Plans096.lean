module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenTriangle44R05.Core

@[expose] public section
namespace EFL13M33Three.TenTriangle44R05
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ps96 : List Plan := [plan baseLines 114 53460624632098741733739437867039985654929701150180602879461969058127895827650 161233602237384069751902300794209618447600833968123861922580513570121796845893685440891574543260690010777518141872382398821692928767677917]
theorem ps96_ok : ps96.all (valid core xs)=true := valids_of_quick (by decide +kernel)
end EFL13M33Three.TenTriangle44R05
