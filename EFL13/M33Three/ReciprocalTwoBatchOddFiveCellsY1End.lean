module
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCellsY1Set0
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCellsY1Set1
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFive.Cells.Y1
open OddThree.OrbitRows
set_option maxRecDepth 8192
def palette : Palette := B0.batch ++ B4.batch ++ B8.batch ++ B12.batch ++ B16.batch ++ B20.batch ++ B24.batch
theorem done : All B0.roots palette := (append (append (append (append (append (append B0.checked B4.checked) B8.checked) B12.checked) B16.checked) B20.checked) B24.checked)
theorem asCells {K : Slim.Kit B0.roots} (eq : K.palette = palette) : CellsOK K := cellsOK eq done
end EFL13M33Three.QuadNine.OddFive.Cells.Y1
