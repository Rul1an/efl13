module
public import EFL13.M33Three.QuadScoreCentre
public import EFL13.M33Three.QuadWeightedRoots
@[expose] public section

namespace EFLTwoQuadTypes.Score
open EFL13M33Three EFL13M33Stars EFL13Geometry EFL13RankSixCatalogue ClaudeM36 StarIso
open EFLPairDerivation MaskStars

def r_ab : List Nat := [15, 120, 145, 162, 196, 136, 384, 640, 1152, 2176, 4224]
def r_oo : List Nat := [15, 120, 145, 162, 896, 132, 136, 192, 1152, 2176, 4224]
def r_oa : List Nat := [15, 120, 145, 162, 388, 136, 192, 640, 1152, 2176, 4224]
def r_ob : List Nat := [15, 120, 145, 162, 448, 132, 136, 640, 1152, 2176, 4224]
def r_oi : List Nat := [15, 120, 145, 162, 392, 132, 192, 640, 1152, 2176, 4224]

def small := [r_ab,r_oo,r_oa,r_ob,r_oi]
def smallColours := [r_ab,r_oo,r_oa,r_oi]
theorem small_keys {c : Counts} (deg : c.oo+c.oa+c.ob+c.oi+c.ab ≤ 3)
    (score : 5 ≤ c.oo+c.oa+c.ob+c.oi+c.ab+c.ab) :
    ∃ r ∈ small, signature 15 120 7 r = c := by
  have eq : c = ⟨0,0,0,0,3⟩ ∨ c = ⟨1,0,0,0,2⟩ ∨ c = ⟨0,1,0,0,2⟩ ∨
      c = ⟨0,0,1,0,2⟩ ∨ c = ⟨0,0,0,1,2⟩ := by
    cases c with
    | mk u a b i x =>
      change u+a+b+i+x ≤ 3 at deg
      change 5 ≤ u+a+b+i+x+x at score
      simp only [Counts.mk.injEq]
      omega
  rcases eq with rfl | rfl | rfl | rfl | rfl
  · exact ⟨r_ab,by decide,by decide⟩
  · exact ⟨r_oo,by decide,by decide⟩
  · exact ⟨r_oa,by decide,by decide⟩
  · exact ⟨r_ob,by decide,by decide⟩
  · exact ⟨r_oi,by decide,by decide⟩

private theorem tested : small.all (fun r => apart (ends 7 r) &&
    StarSignature.check 15 120 7 r && (r == coreMasks 15 120 7 r)) = true := by decide +kernel

theorem small_geometry {r : List Nat} (hr : r ∈ small) :
    Star (starOf (decoded r) 7) ∧ Actual.rootEqualities 15 120 7 r := by
  have h := List.all_eq_true.mp tested r hr
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  have star := physical_star (p := 7) (r := r) h.1.1
  exact ⟨star,StarSignature.bridge star h.1.1 h.1.2,
    (congrArg decoded h.2).trans (decode_core ..)⟩

theorem small_colour {r : List Nat} (hr : r ∈ small)
    (haveColours : ∀ s ∈ smallColours, CoreSol (decoded s)) : CoreSol (decoded r) := by
  simp only [small,List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact haveColours r_ab (by decide)
  · exact haveColours r_oo (by decide)
  · exact haveColours r_oa (by decide)
  · exact colour_of_mask_permutation (w := 0xcba9872103654) (by decide +kernel)
      (haveColours r_oa (by decide))
  · exact haveColours r_oi (by decide)

end EFLTwoQuadTypes.Score
