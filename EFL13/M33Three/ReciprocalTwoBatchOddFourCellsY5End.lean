module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY5Set0
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY5Set1
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY5Set2
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY5Set3
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY5Set4
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY5Set5
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y5
open OddThree.OrbitRows
set_option maxRecDepth 8192
def palette : Palette := B0.batch ++ B4.batch ++ B8.batch ++ B12.batch ++ B16.batch ++ B20.batch ++ B24.batch ++ B28.batch ++ B32.batch ++ B36.batch ++ B40.batch ++ B44.batch ++ B48.batch ++ B52.batch ++ B56.batch ++ B60.batch ++ B64.batch ++ B68.batch ++ B72.batch ++ B76.batch ++ B80.batch ++ B83.batch
theorem done : All B0.roots palette := (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append B0.checked B4.checked) B8.checked) B12.checked) B16.checked) B20.checked) B24.checked) B28.checked) B32.checked) B36.checked) B40.checked) B44.checked) B48.checked) B52.checked) B56.checked) B60.checked) B64.checked) B68.checked) B72.checked) B76.checked) B80.checked) B83.checked)
theorem asCells {K : Slim.Kit B0.roots} (eq : K.palette = palette) : OddFour.CellsOK K := cellsOK eq done
end EFL13M33Three.QuadNine.OddFour.Cells.Y5
