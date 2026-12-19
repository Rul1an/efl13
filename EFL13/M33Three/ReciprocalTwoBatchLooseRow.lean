module
public import EFL13.M33Three.ReciprocalPairHits
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10.Few
open Finset EFLOuter Outside
open EFL13Geometry (Family)

/-- Remove one line, including all occurrences of its mask. -/
def loose (D : Stripe3.Board) (r : Rep) : ℕ :=
  r.foldr (fun m acc => possible D (r.filter (· != m)) ||| acc) 0

private theorem foldHit {f : ℕ → ℕ} {k : ℕ} (u : List ℕ)
    (h : (u.foldr (fun m acc => f m ||| acc) 0).testBit k = true) :
    ∃ m ∈ u, (f m).testBit k = true := by
  induction u with
  | nil => simp at h
  | cons m u ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hit|rest
    · exact ⟨m,List.mem_cons_self,hit⟩
    obtain ⟨t,v,w⟩ := ih rest
    exact ⟨t,List.mem_cons_of_mem _ v,w⟩

theorem looseOK {D : Stripe3.Board} {A : Family} {r : Rep} {g : Line → Shade} {k : ℕ}
    (br : A.image mask = r.toFinset) (bit : (loose D r).testBit k = true)
    (vg : ∀ M ∈ A, Stripe3.lit D k M (g M)) : ∃ L ∈ A, Rain60 g (A.erase L) := by
  obtain ⟨m,mem,hit⟩ := foldHit (f := fun m => possible D (r.filter (· != m))) r bit
  rw [← List.mem_toFinset,← br] at mem
  obtain ⟨L,l,rfl⟩ := mem_image.mp mem
  have eq : (A.erase L).image mask = (r.filter (· != mask L)).toFinset := by
    rw [image_erase mask_injective,br]
    ext t
    simp [and_comm]
  exact ⟨L,l,rowOK eq hit (fun M h => vg M (mem_of_mem_erase h))⟩

end EFL13M33Three.QuadNine.Walk10.Few
