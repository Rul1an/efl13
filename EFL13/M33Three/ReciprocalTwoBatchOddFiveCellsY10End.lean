module
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCellsY10B0
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCellsY10B4
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCellsY10B8
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCellsY10B12
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCellsY10B16
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCellsY10B20
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFive.Cells.Y10
open OddThree.OrbitRows
set_option maxRecDepth 8192
def palette : Palette := B0.batch ++ B4.batch ++ B8.batch ++ B12.batch ++ B16.batch ++ B20.batch
theorem done : All B0.roots palette := (append (append (append (append (append B0.checked B4.checked) B8.checked) B12.checked) B16.checked) B20.checked)
theorem asCells {K : Slim.Kit B0.roots} (eq : K.palette = palette) : CellsOK K := cellsOK eq done
end EFL13M33Three.QuadNine.OddFive.Cells.Y10
