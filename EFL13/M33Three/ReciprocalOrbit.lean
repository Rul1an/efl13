module
public import EFL13.M33Three.ReciprocalEarly
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10
open Finset EFLOuter
open EFL13Geometry (Family)

def orbitStep (roots : Rep) (reps : List Rep) (r : Rep) (s : ℕ) :=
  packedOK s && (sortL (roots.map (img s)) == roots) &&
    reps.contains (sortL (r.map (img s)))

theorem orbitStepOK {T A : Family} {roots r : Rep} {reps : List Rep} {s : ℕ}
    (ls : Stripe3.Listed T roots) (eq : A.image mask = r.toFinset)
    (ok : orbitStep roots reps r s = true) :
    ∃ σ : P ↪ P, firstTen.map σ = firstTen ∧ Stripe3.Listed (send σ T) roots ∧
      ∃ q ∈ reps, (send σ A).image mask = q.toFinset := by
  simp only [orbitStep, packedOK, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at ok
  obtain ⟨⟨⟨surj,inside⟩,stable⟩,hit⟩ := ok
  let σ := emb s surj
  have move (F : Family) (v : Rep) (h : F.image mask = v.toFinset) :
      (send σ F).image mask = (sortL (v.map (img s))).toFinset := by
    have comp : (mask ∘ fun M : Line => M.map σ) = img s ∘ mask :=
      funext (fun M => (img_mask s σ (fun _ => rfl) M).symm)
    rw [send, image_image, comp, ← image_image, h, sortL,
      List.toFinset_eq_of_perm _ _ (List.perm_insertionSort _ _)]
    ext i
    simp
  refine ⟨σ, ?_, ?_, _, hit, move A r eq⟩
  · apply mask_injective
    rw [← img_mask s σ (fun _ => rfl), firstMask, inside]
  · have moved := move T roots ls
    rw [stable] at moved
    exact moved

end EFL13M33Three.QuadNine.Walk10
