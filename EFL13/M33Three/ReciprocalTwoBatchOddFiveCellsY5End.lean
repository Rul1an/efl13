module
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCellsY5Set0
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCellsY5Set1
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCellsY5Set2
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFive.Cells.Y5
open OddThree.OrbitRows
set_option maxRecDepth 8192
def palette : Palette := B0.batch ++ B4.batch ++ B8.batch ++ B12.batch ++ B16.batch ++ B20.batch ++ B24.batch ++ B28.batch ++ B32.batch ++ B36.batch ++ B40.batch ++ B44.batch
theorem done : All B0.roots palette := (append (append (append (append (append (append (append (append (append (append (append B0.checked B4.checked) B8.checked) B12.checked) B16.checked) B20.checked) B24.checked) B28.checked) B32.checked) B36.checked) B40.checked) B44.checked)
theorem asCells {K : Slim.Kit B0.roots} (eq : K.palette = palette) : CellsOK K := cellsOK eq done
end EFL13M33Three.QuadNine.OddFive.Cells.Y5
