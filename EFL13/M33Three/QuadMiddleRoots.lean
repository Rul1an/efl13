module
public import EFL13.M33Three.QuadWeightedRoots
@[expose] public section

namespace EFLTwoQuadTypes
open EFLPairDerivation EFL13M33Three EFL13M33Stars
open EFL13RankSixCatalogue EFL13Geometry Finset

def middleKey (tight : Bool) (c : Counts) : Bool :=
  decide (5 ≤ c.oo+c.oa+c.ob+c.oi+c.ab) ||
    (decide ((if tight then 2 else 1) ≤ c.ab) && decide (c.oo ≤ c.ab))

def middleTargets (tight : Bool) :=
  remaining36.filter fun r => middleKey tight (signature 15 120 7 r)

private def baseline : List (List Nat) := [roots1[36],roots1[39],roots1[48],roots1[58],roots1[59]]

private theorem closed_ok {r} (h : r ∈ baseline) : CoreSol (decoded r) := by
  simp only [baseline,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact colour36
  · exact colour39
  · exact colour48
  · exact colour58
  · exact colour59

private def known (b : Bool) (r : List Nat) := (middleTargets b).contains r || baseline.contains r

private theorem target_ok {b r} (h : known b r = true) (col : ∀ s ∈ middleTargets b, CoreSol (decoded s)) :
    CoreSol (decoded r) := by
  simp only [known,Bool.or_eq_true] at h
  rcases h with hr | hr
  · exact col r (List.contains_iff_mem.mp hr)
  · exact closed_ok (List.contains_iff_mem.mp hr)

set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem coverage (b : Bool) : roots1.all (fun r =>
    !middleKey b (signature 15 120 7 r) || known b r ||
      swaps20.any (fun m => r == m.1 && known b m.2.1 && moved m.2.2 r m.2.1)) = true := by
  cases b <;> decide +kernel

theorem middle_root_colour {b r} (hr : r ∈ roots1) (hk : middleKey b (signature 15 120 7 r) = true)
    (col : ∀ s ∈ middleTargets b, CoreSol (decoded s)) : CoreSol (decoded r) := by
  have h := List.all_eq_true.mp (coverage b) r hr
  simp only [hk,Bool.not_true,Bool.false_or,Bool.or_eq_true] at h
  rcases h with h | h
  · exact target_ok h col
  · obtain ⟨m,_,ok⟩ := List.any_eq_true.mp h
    obtain ⟨a,ok⟩ := Bool.and_eq_true_iff.mp ok
    exact colour_of_mask_permutation ok (target_ok (Bool.and_eq_true_iff.mp a).2 col)

theorem middle_sizes : (middleTargets true).length = 20 ∧ (middleTargets false).length = 26 := by
  decide +kernel

end EFLTwoQuadTypes
