module
public import EFL13.M33Three.PivotMap
@[expose] public section

namespace EFL13M33Three.SixAB
open EFL13Geometry EFL13RankSixCatalogue Finset

def leftPt (i : Fin 3) : Fin 13 := ⟨i.val,by omega⟩
def rightPt (i : Fin 3) : Fin 13 := ⟨4+i.val,by omega⟩
def outsidePt (i : Fin 6) : Fin 13 := ⟨7+i.val,by omega⟩

theorem label_quads {A B : Line} (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (l : ↥(A \ B) ≃ Fin 3) (r : ↥(B \ A) ≃ Fin 3)
    (v : ↥((A ∪ B)ᶜ) ≃ Fin 6) :
    ∃ σ : Equiv.Perm (Fin 13), A.map σ.toEmbedding = line 15 ∧
      B.map σ.toEmbedding = line 120 ∧
      (∀ x, σ x.val = leftPt (l x)) ∧ (∀ y, σ y.val = rightPt (r y)) ∧
      (∀ p, σ p.val = outsidePt (v p)) := by
  classical
  let label (x : Fin 13) : Fin 13 :=
    if hl : x ∈ A \ B then leftPt (l ⟨x,hl⟩)
    else if hr : x ∈ B \ A then rightPt (r ⟨x,hr⟩)
    else if ho : x ∈ (A ∪ B)ᶜ then outsidePt (v ⟨x,ho⟩) else 3
  have labL (x : ↥(A \ B)) : label x.val = leftPt (l x) := by
    dsimp only [label]
    rw [dite_eq_left x.property]
  have labR (y : ↥(B \ A)) : label y.val = rightPt (r y) := by
    have hl : y.val ∉ A \ B := fun h => (mem_sdiff.mp y.property).2 (mem_sdiff.mp h).1
    dsimp only [label]
    rw [dite_eq_right hl,dite_eq_left y.property]
  have labO (p : ↥((A ∪ B)ᶜ)) : label p.val = outsidePt (v p) := by
    have hl : p.val ∉ A \ B := fun h => (mem_compl.mp p.property) (mem_union_left _ (mem_sdiff.mp h).1)
    have hr : p.val ∉ B \ A := fun h => (mem_compl.mp p.property) (mem_union_right _ (mem_sdiff.mp h).1)
    dsimp only [label]
    rw [dite_eq_right hl,dite_eq_right hr,dite_eq_left p.property]
  have labC {x : Fin 13} (xa : x ∈ A) (xb : x ∈ B) : label x = 3 := by simp [label,xa,xb]
  have surj : Function.Surjective label := by
    intro z
    by_cases small : z.val < 3
    · let i : Fin 3 := ⟨z.val,small⟩
      exact ⟨_,(labL (l.symm i)).trans (by rw [l.apply_symm_apply]; rfl)⟩
    by_cases common : z.val = 3
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
      exact ⟨x,(labC (mem_inter.mp hx).1 (mem_inter.mp hx).2).trans (Fin.ext common.symm)⟩
    by_cases middle : z.val < 7
    · let i : Fin 3 := ⟨z.val-4,by omega⟩
      exact ⟨_,(labR (r.symm i)).trans (by rw [r.apply_symm_apply]; apply Fin.ext; change 4+(z.val-4) = z.val; omega)⟩
    · let i : Fin 6 := ⟨z.val-7,by omega⟩
      exact ⟨_,(labO (v.symm i)).trans (by rw [v.apply_symm_apply]; apply Fin.ext; change 7+(z.val-7) = z.val; omega)⟩
  let σ := Equiv.ofBijective label ⟨Finite.injective_iff_surjective.mpr surj,surj⟩
  refine ⟨σ,?_,?_,labL,labR,labO⟩
  · apply eq_of_subset_of_card_le _ (by rw [card_map,a]; decide)
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    change label x ∈ line 15
    by_cases xb : x ∈ B
    · rw [labC hx xb]; decide
    · rw [labL ⟨x,mem_sdiff.mpr ⟨hx,xb⟩⟩]
      exact (by decide +kernel : ∀ i : Fin 3, leftPt i ∈ line 15) _
  · apply eq_of_subset_of_card_le _ (by rw [card_map,b]; decide)
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    change label x ∈ line 120
    by_cases xa : x ∈ A
    · rw [labC xa hx]; decide
    · rw [labR ⟨x,mem_sdiff.mpr ⟨hx,xa⟩⟩]
      exact (by decide +kernel : ∀ i : Fin 3, rightPt i ∈ line 120) _

end EFL13M33Three.SixAB
