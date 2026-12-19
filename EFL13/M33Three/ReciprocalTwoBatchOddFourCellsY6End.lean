module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY6B0
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY6B4
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY6B8
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY6B12
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY6B16
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY6B20
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY6B24
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY6B28
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY6B32
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY6B36
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y6
open OddThree.OrbitRows
set_option maxRecDepth 8192
def palette : Palette := B0.batch ++ B4.batch ++ B8.batch ++ B12.batch ++ B16.batch ++ B20.batch ++ B24.batch ++ B28.batch ++ B32.batch ++ B36.batch
theorem done : All B0.roots palette := (append (append (append (append (append (append (append (append (append B0.checked B4.checked) B8.checked) B12.checked) B16.checked) B20.checked) B24.checked) B28.checked) B32.checked) B36.checked)
theorem asCells {K : Slim.Kit B0.roots} (eq : K.palette = palette) : OddFour.CellsOK K := cellsOK eq done
end EFL13M33Three.QuadNine.OddFour.Cells.Y6
