module
public import EFL13.Outer8Keys.S11B00
public import EFL13.Outer8Keys.S11B01
public import EFL13.Outer8Keys.S11B02
public import EFL13.Outer8Keys.S11B03
public import EFL13.Outer8Keys.S11B04
public import EFL13.Outer8Keys.S11B05
public import EFL13.Outer8Keys.S11B06
public import EFL13.Outer8Keys.S11B07
public import EFL13.Outer8Keys.S11B08
public import EFL13.Outer8Keys.S11B09
public import EFL13.Outer8Keys.S11B10
@[expose] public section
namespace EFLOuter8Keys
open EFLOuter8 EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 12000
theorem good11 : goodCodes [7, 25, 42, 52, 76, 146, 225, 66, 132, 136, 80] (codes [7, 25, 42, 52, 76, 146, 225, 66, 132, 136, 80]) := by
  have eq : codes [7, 25, 42, 52, 76, 146, 225, 66, 132, 136, 80] = (S11B00.rows.map Prod.fst) ++ (S11B01.rows.map Prod.fst) ++ (S11B02.rows.map Prod.fst) ++ (S11B03.rows.map Prod.fst) ++ (S11B04.rows.map Prod.fst) ++ (S11B05.rows.map Prod.fst) ++ (S11B06.rows.map Prod.fst) ++ (S11B07.rows.map Prod.fst) ++ (S11B08.rows.map Prod.fst) ++ (S11B09.rows.map Prod.fst) ++ (S11B10.rows.map Prod.fst) := by decide +kernel
  rw [eq]
  exact (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good S11B00.ok S11B01.ok) S11B02.ok) S11B03.ok) S11B04.ok) S11B05.ok) S11B06.ok) S11B07.ok) S11B08.ok) S11B09.ok) S11B10.ok)
end EFLOuter8Keys
