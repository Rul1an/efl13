module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY2B0
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY2B4
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY2B8
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY2B12
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y2
open OddThree.OrbitRows
set_option maxRecDepth 8192
def palette : Palette := B0.batch ++ B4.batch ++ B8.batch ++ B12.batch
theorem done : All B0.roots palette := (append (append (append B0.checked B4.checked) B8.checked) B12.checked)
theorem asCells {K : Slim.Kit B0.roots} (eq : K.palette = palette) : OddFour.CellsOK K := cellsOK eq done
end EFL13M33Three.QuadNine.OddFour.Cells.Y2
