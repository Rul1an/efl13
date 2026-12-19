module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenTriangle53R04.Core

@[expose] public section
namespace EFL13M33Three.TenTriangle53R04
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ps72 : List Plan := [plan baseLines 114 39099722080126837285249339316516384556352576850577724803495637474258882613351 21546414237701755247859389374575140640952055340637174253719311200357231771608842086920673395342892945427810368992425167215002773761119701]
theorem ps72_ok : ps72.all (valid core xs)=true := valids_of_quick (by decide +kernel)
end EFL13M33Three.TenTriangle53R04
