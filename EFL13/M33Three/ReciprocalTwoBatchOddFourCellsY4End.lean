module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY4B0
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY4B4
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y4
open OddThree.OrbitRows
set_option maxRecDepth 8192
def palette : Palette := B0.batch ++ B4.batch
theorem done : All B0.roots palette := (append B0.checked B4.checked)
theorem asCells {K : Slim.Kit B0.roots} (eq : K.palette = palette) : OddFour.CellsOK K := cellsOK eq done
end EFL13M33Three.QuadNine.OddFour.Cells.Y4
