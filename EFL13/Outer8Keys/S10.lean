module
public import EFL13.Outer8Keys.S10B00
public import EFL13.Outer8Keys.S10B01
public import EFL13.Outer8Keys.S10B02
public import EFL13.Outer8Keys.S10B03
public import EFL13.Outer8Keys.S10B04
public import EFL13.Outer8Keys.S10B05
public import EFL13.Outer8Keys.S10B06
public import EFL13.Outer8Keys.S10B07
public import EFL13.Outer8Keys.S10B08
public import EFL13.Outer8Keys.S10B09
public import EFL13.Outer8Keys.S10B10
@[expose] public section
namespace EFLOuter8Keys
open EFLOuter8 EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 12000
theorem good10 : goodCodes [7, 25, 42, 52, 76, 82, 225, 130, 132, 136, 144] (codes [7, 25, 42, 52, 76, 82, 225, 130, 132, 136, 144]) := by
  have eq : codes [7, 25, 42, 52, 76, 82, 225, 130, 132, 136, 144] = (S10B00.rows.map Prod.fst) ++ (S10B01.rows.map Prod.fst) ++ (S10B02.rows.map Prod.fst) ++ (S10B03.rows.map Prod.fst) ++ (S10B04.rows.map Prod.fst) ++ (S10B05.rows.map Prod.fst) ++ (S10B06.rows.map Prod.fst) ++ (S10B07.rows.map Prod.fst) ++ (S10B08.rows.map Prod.fst) ++ (S10B09.rows.map Prod.fst) ++ (S10B10.rows.map Prod.fst) := by decide +kernel
  rw [eq]
  exact (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good (append_good S10B00.ok S10B01.ok) S10B02.ok) S10B03.ok) S10B04.ok) S10B05.ok) S10B06.ok) S10B07.ok) S10B08.ok) S10B09.ok) S10B10.ok)
end EFLOuter8Keys
