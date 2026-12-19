module
public import EFL13.M33Three.FourGuardInk
@[expose] public section
namespace EFL13M33Three.FourSpare
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars ExtraPalette TwoSpare Finset
theorem guard_row (u v : Fin 13) (core xs : List Nat) (t tag : Nat) (rs : List Ticket)
    (sizes : (MaskCompletion.filled (t::core)).all (fun k => decide (2 ≤ (line k).card)) = true)
    (ok : rs.all (goodGuard (line tag) (MaskCompletion.filled (t::core))) = true)
    (cov : ((later t xs).toFinset \ (rs.flatMap (fun r => r.2.map Prod.fst)).toFinset).card ≤ 2)
    (few : (((later t xs).toFinset \ (rs.flatMap (fun r => r.2.map Prod.fst)).toFinset).filter
         (fun m => Hot (line tag) (line m))).card ≤ 1)
    (control : (later t xs).all (fun k => decide (Hot (line tag) (line k) →
         u ∈ line k ∧ v ∉ line k)) = true) :
    Guard u v 3 (t::core) (later t xs) := by
  apply guarded_three _ (line tag) u v (decodeGuard _ rfl sizes rs ok)
  · simpa only [offered,List.flatMap_map,Function.comp_def,painted] using cov
  · simpa only [offered,List.flatMap_map,Function.comp_def,painted] using few
  exact fun k hk => of_decide_eq_true (List.all_eq_true.mp control k hk)

theorem no_flag {core xs : List Nat} (h : Guard 3 3 4 core xs) : Solve 4 core xs := by
  intro D size sub
  apply h D size sub
  have eq : D.filter (fun L => (3 : Fin 13) ∈ L ∧ (3 : Fin 13) ∉ L) = ∅ := by ext; simp
  unfold Limited
  rw [eq,card_empty]
  decide
end EFL13M33Three.FourSpare
