module
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCellsY3B0
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCellsY3B4
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCellsY3B8
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFive.Cells.Y3
open OddThree.OrbitRows
set_option maxRecDepth 8192
def palette : Palette := B0.batch ++ B4.batch ++ B8.batch
theorem done : All B0.roots palette := (append (append B0.checked B4.checked) B8.checked)
theorem asCells {K : Slim.Kit B0.roots} (eq : K.palette = palette) : CellsOK K := cellsOK eq done
end EFL13M33Three.QuadNine.OddFive.Cells.Y3
