module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY3B0
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY3B4
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY3B8
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY3B12
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY3B16
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY3B20
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY3B24
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY3B28
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY3B32
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY3B36
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY3B40
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY3B44
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY3B48
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY3B52
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY3B56
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY3B60
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY3B64
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY3B68
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY3B72
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y3
open OddThree.OrbitRows
set_option maxRecDepth 8192
def palette : Palette := B0.batch ++ B4.batch ++ B8.batch ++ B12.batch ++ B16.batch ++ B20.batch ++ B24.batch ++ B28.batch ++ B32.batch ++ B36.batch ++ B40.batch ++ B44.batch ++ B48.batch ++ B52.batch ++ B56.batch ++ B60.batch ++ B64.batch ++ B68.batch ++ B72.batch
theorem done : All B0.roots palette := (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append B0.checked B4.checked) B8.checked) B12.checked) B16.checked) B20.checked) B24.checked) B28.checked) B32.checked) B36.checked) B40.checked) B44.checked) B48.checked) B52.checked) B56.checked) B60.checked) B64.checked) B68.checked) B72.checked)
theorem asCells {K : Slim.Kit B0.roots} (eq : K.palette = palette) : OddFour.CellsOK K := cellsOK eq done
end EFL13M33Three.QuadNine.OddFour.Cells.Y3
