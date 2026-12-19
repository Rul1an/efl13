module
public import EFL13.M33Three.QuadMiddleRoots
@[expose] public section

namespace EFLTwoQuadTypes.Score
open EFL13M33Three EFL13M33Stars EFLPairDerivation

def sufficient (c : Counts) : Bool := decide (5 ≤ c.oo+c.oa+c.ob+c.oi+c.ab+c.ab)
def extra : List (List Nat) := [roots1[1],roots1[2]]
def largeColours := extra ++ middleTargets false

private theorem table : roots1.all (fun r => !sufficient (signature 15 120 7 r) ||
    middleKey false (signature 15 120 7 r) || extra.contains r ||
    swaps20.any (fun m => r == m.1 && extra.contains m.2.1 && moved m.2.2 r m.2.1)) = true := by
  decide +kernel

theorem large_colour {r} (hr : r ∈ roots1) (hk : sufficient (signature 15 120 7 r) = true)
    (col : ∀ s ∈ largeColours, CoreSol (decoded s)) : CoreSol (decoded r) := by
  have t := List.all_eq_true.mp table r hr
  simp only [hk,Bool.not_true,Bool.false_or,Bool.or_eq_true] at t
  rcases t with (mid | extra) | mapped
  · exact middle_root_colour hr mid (fun s hs => col s (List.mem_append.mpr (Or.inr hs)))
  · exact col r (List.mem_append.mpr (Or.inl (List.contains_iff_mem.mp extra)))
  · obtain ⟨m,_,ok⟩ := List.any_eq_true.mp mapped
    obtain ⟨and1,mv⟩ := Bool.and_eq_true_iff.mp ok
    exact colour_of_mask_permutation mv
      (col _ (List.mem_append.mpr (Or.inl (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp and1).2))))

theorem large_size : largeColours.Nodup ∧ largeColours.length = 28 := by decide +kernel
end EFLTwoQuadTypes.Score
