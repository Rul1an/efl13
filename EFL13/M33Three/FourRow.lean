module
public import EFL13.M33Three.FourStep
public import EFL13.M33Three.FourInk
@[expose] public section
namespace EFL13M33Three.FourSpare
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars ExtraPalette TwoSpare Finset
theorem row (core xs : List Nat) (t : Nat) (rs : List Ticket)
    (sizes : (MaskCompletion.filled (t::core)).all (fun u => decide (2 ≤ (line u).card)) = true)
    (ok : rs.all (good (MaskCompletion.filled (t::core))) = true)
    (cov : ((later t xs).toFinset \ (rs.flatMap (fun r => r.2.map Prod.fst)).toFinset).card ≤ 2) :
    Solve 3 (t::core) (later t xs) := by
  apply three _ (decode rfl sizes rs ok)
  simpa only [offered,List.flatMap_map,Function.comp_def,batch] using cov
end EFL13M33Three.FourSpare
