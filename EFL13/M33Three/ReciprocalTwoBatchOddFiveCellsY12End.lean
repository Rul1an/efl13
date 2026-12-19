module
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCellsY12B0
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCellsY12B4
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFive.Cells.Y12
open OddThree.OrbitRows
set_option maxRecDepth 8192
def palette : Palette := B0.batch ++ B4.batch
theorem done : All B0.roots palette := (append B0.checked B4.checked)
theorem asCells {K : Slim.Kit B0.roots} (eq : K.palette = palette) : CellsOK K := cellsOK eq done
end EFL13M33Three.QuadNine.OddFive.Cells.Y12
