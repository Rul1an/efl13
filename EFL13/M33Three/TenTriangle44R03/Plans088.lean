module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenTriangle44R03.Core

@[expose] public section
namespace EFL13M33Three.TenTriangle44R03
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ps88 : List Plan := [plan baseLines 114 11966324841318880020595218984961079340333452958806577415676943708087793490514 147428590389873525641769367594455886808279727042282114095199864047254240696790023949224871320157503111596785014513344516170888578313542875]
theorem ps88_ok : ps88.all (valid core xs)=true := valids_of_quick (by decide +kernel)
end EFL13M33Three.TenTriangle44R03
