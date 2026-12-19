module
public import EFL13.Outer8.CanonCodes
public import EFL13.Outer8Keys.S13B00
public import EFL13.Outer8Keys.S13B01
public import EFL13.Outer8Keys.S13B02
public import EFL13.Outer8Keys.S13B03
public import EFL13.Outer8Keys.S13B04
public import EFL13.Outer8Keys.S13B05
public import EFL13.Outer8Keys.S13B06
public import EFL13.Outer8Keys.S13B07
public import EFL13.Outer8Keys.S13B08
public import EFL13.Outer8Keys.S13B09
public import EFL13.Outer8Keys.S13B10
public import EFL13.Outer8Keys.S13B11
public import EFL13.Outer8Keys.S13B12
public import EFL13.Outer8Keys.S13B13
public import EFL13.Outer8Keys.S13B14
public import EFL13.Outer8Keys.S13B15
public import EFL13.Outer8Keys.S13B16
public import EFL13.Outer8Keys.S13B17
public import EFL13.Outer8Keys.S13B18
public import EFL13.Outer8Keys.S13B19
public import EFL13.Outer8Keys.S13B20
public import EFL13.Outer8Keys.S13B21
public import EFL13.Outer8Keys.S13B22
public import EFL13.Outer8Keys.S13B23
public import EFL13.Outer8Keys.S13B24
public import EFL13.Outer8Keys.S13B25
public import EFL13.Outer8Keys.S13B26
public import EFL13.Outer8Keys.S13B27
public import EFL13.Outer8Keys.S13B28
public import EFL13.Outer8Keys.S13B29
public import EFL13.Outer8Keys.S13B30
public import EFL13.Outer8Keys.S13B31
public import EFL13.Outer8Keys.S13B32
@[expose] public section
namespace EFLOuter8Keys
open EFLOuter8 EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem good13 : goodCodes [7, 25, 42, 52, 76, 210, 33, 65, 129, 132, 136, 96, 160] (canonicalCodes [7, 25, 42, 52, 76, 210, 33, 65, 129, 132, 136, 96, 160] 0) := by
  have eq : canonicalCodes [7, 25, 42, 52, 76, 210, 33, 65, 129, 132, 136, 96, 160] 0 = (S13B00.rows.map Prod.fst) ++ (S13B01.rows.map Prod.fst) ++ (S13B02.rows.map Prod.fst) ++ (S13B03.rows.map Prod.fst) ++ (S13B04.rows.map Prod.fst) ++ (S13B05.rows.map Prod.fst) ++ (S13B06.rows.map Prod.fst) ++ (S13B07.rows.map Prod.fst) ++ (S13B08.rows.map Prod.fst) ++ (S13B09.rows.map Prod.fst) ++ (S13B10.rows.map Prod.fst) ++ (S13B11.rows.map Prod.fst) ++ (S13B12.rows.map Prod.fst) ++ (S13B13.rows.map Prod.fst) ++ (S13B14.rows.map Prod.fst) ++ (S13B15.rows.map Prod.fst) ++ (S13B16.rows.map Prod.fst) ++ (S13B17.rows.map Prod.fst) ++ (S13B18.rows.map Prod.fst) ++ (S13B19.rows.map Prod.fst) ++ (S13B20.rows.map Prod.fst) ++ (S13B21.rows.map Prod.fst) ++ (S13B22.rows.map Prod.fst) ++ (S13B23.rows.map Prod.fst) ++ (S13B24.rows.map Prod.fst) ++ (S13B25.rows.map Prod.fst) ++ (S13B26.rows.map Prod.fst) ++ (S13B27.rows.map Prod.fst) ++ (S13B28.rows.map Prod.fst) ++ (S13B29.rows.map Prod.fst) ++ (S13B30.rows.map Prod.fst) ++ (S13B31.rows.map Prod.fst) ++ (S13B32.rows.map Prod.fst) := by decide +kernel
  rw [eq]
  exact (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good S13B00.ok S13B01.ok) S13B02.ok) S13B03.ok) S13B04.ok) S13B05.ok) S13B06.ok) S13B07.ok) S13B08.ok) S13B09.ok) S13B10.ok) S13B11.ok) S13B12.ok) S13B13.ok) S13B14.ok) S13B15.ok) S13B16.ok) S13B17.ok) S13B18.ok) S13B19.ok) S13B20.ok) S13B21.ok) S13B22.ok) S13B23.ok) S13B24.ok) S13B25.ok) S13B26.ok) S13B27.ok) S13B28.ok) S13B29.ok) S13B30.ok) S13B31.ok) S13B32.ok)
end EFLOuter8Keys
