module
public import EFL13.M33Three.Quad36Remaining
@[expose] public section

namespace EFLTwoQuadTypes
open EFLPairDerivation EFL13M33Three EFL13M33Stars
open EFL13RankSixCatalogue EFL13Geometry Finset

theorem colour_of_mask_permutation {src dst w} (ok : moved w src dst = true)
    (sol : CoreSol (decoded dst)) : CoreSol (decoded src) := by
  simp only [moved,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨full,fw⟩,bw⟩ := ok
  obtain ⟨e,he⟩ := permutation_of_full w full
  apply core_orbit e _ sol
  have memD {L : Line} {ms : List Nat} : L ∈ decoded ms ↔ ∃ m ∈ ms, line m = L := by simp [decoded]
  ext L
  constructor
  · intro hl
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hl
    obtain ⟨n,hn,rfl⟩ := memD.mp hS
    exact memD.mpr ⟨_,List.contains_iff_mem.mp (List.all_eq_true.mp fw _ (List.mem_map.mpr ⟨n,hn,rfl⟩)),(he n).symm⟩
  · intro hl
    obtain ⟨n,hn,rfl⟩ := memD.mp hl
    obtain ⟨k,hk,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp bw _ hn))
    exact mem_image.mpr ⟨line k,memD.mpr ⟨k,hk,rfl⟩,(he k).trans (congrArg line eq)⟩



def strongKey (five : Bool) (c : Counts) : Bool :=
  decide (5 ≤ c.oo+c.oa+c.ob+c.oi+c.ab) || (!five && decide (c.oo ≤ c.ab))

def colourTargets (five : Bool) :=
  remaining36.filter fun r => strongKey five (signature 15 120 7 r)

private def closed : List (List Nat) := [roots1[36],roots1[39],roots1[48],roots1[58],roots1[59]]

private theorem closed_ok {r} (h : r ∈ closed) : CoreSol (decoded r) := by
  simp only [closed,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact colour36
  · exact colour39
  · exact colour48
  · exact colour58
  · exact colour59

private def known (b : Bool) (r : List Nat) := (colourTargets b).contains r || closed.contains r

private theorem target_ok {b r} (h : known b r = true) (col : ∀ s ∈ colourTargets b, CoreSol (decoded s)) :
    CoreSol (decoded r) := by
  simp only [known,Bool.or_eq_true] at h
  rcases h with hr | hr
  · exact col r (List.contains_iff_mem.mp hr)
  · exact closed_ok (List.contains_iff_mem.mp hr)

set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem coverage (b : Bool) : roots1.all (fun r =>
    !strongKey b (signature 15 120 7 r) || known b r ||
      swaps20.any (fun m => r == m.1 && known b m.2.1 && moved m.2.2 r m.2.1)) = true := by
  cases b <;> decide +kernel

theorem weighted_root_colour {b r} (hr : r ∈ roots1) (hk : strongKey b (signature 15 120 7 r) = true)
    (col : ∀ s ∈ colourTargets b, CoreSol (decoded s)) : CoreSol (decoded r) := by
  have h := List.all_eq_true.mp (coverage b) r hr
  simp only [hk,Bool.not_true,Bool.false_or,Bool.or_eq_true] at h
  rcases h with h | h
  · exact target_ok h col
  · obtain ⟨m,_,ok⟩ := List.any_eq_true.mp h
    obtain ⟨a,ok⟩ := Bool.and_eq_true_iff.mp ok
    exact colour_of_mask_permutation ok (target_ok (Bool.and_eq_true_iff.mp a).2 col)

theorem weighted_sizes : (colourTargets true).length = 13 ∧ (colourTargets false).length = 30 := by
  decide +kernel

end EFLTwoQuadTypes
