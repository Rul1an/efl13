module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY1Set0
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY1Set1
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY1Set2
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY1Set3
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY1Set4
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY1Set5
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY1Set6
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY1Set7
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY1Set8
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY1Set9
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1
open OddThree.OrbitRows
set_option maxRecDepth 8192
def palette : Palette := B0.batch ++ B4.batch ++ B8.batch ++ B12.batch ++ B16.batch ++ B20.batch ++ B24.batch ++ B28.batch ++ B32.batch ++ B36.batch ++ B40.batch ++ B44.batch ++ B48.batch ++ B52.batch ++ B56.batch ++ B60.batch ++ B64.batch ++ B68.batch ++ B72.batch ++ B76.batch ++ B80.batch ++ B84.batch ++ B88.batch ++ B92.batch ++ B96.batch ++ B100.batch ++ B104.batch ++ B108.batch ++ B112.batch ++ B116.batch ++ B120.batch ++ B124.batch ++ B128.batch ++ B132.batch ++ B136.batch ++ B140.batch ++ B144.batch ++ B145.batch ++ B146.batch
theorem done : All B0.roots palette := (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append B0.checked B4.checked) B8.checked) B12.checked) B16.checked) B20.checked) B24.checked) B28.checked) B32.checked) B36.checked) B40.checked) B44.checked) B48.checked) B52.checked) B56.checked) B60.checked) B64.checked) B68.checked) B72.checked) B76.checked) B80.checked) B84.checked) B88.checked) B92.checked) B96.checked) B100.checked) B104.checked) B108.checked) B112.checked) B116.checked) B120.checked) B124.checked) B128.checked) B132.checked) B136.checked) B140.checked) B144.checked) B145.checked) B146.checked)
theorem asCells {K : Slim.Kit B0.roots} (eq : K.palette = palette) : OddFour.CellsOK K := cellsOK eq done
end EFL13M33Three.QuadNine.OddFour.Cells.Y1
