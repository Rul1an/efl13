module
public import EFL13.M33Three.QuadEightForms
public import EFL13.M33Three.CycleWordLift
public import EFL13.M33Three.Quad99Row
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars
open SixCycles.WordOrder Finset

/-- Two deleted exterior triples take colour 13 as soon as the remaining six
triples and the quads have been encoded by an admissible cycle word. -/
theorem eight_from_word {Q : Family} (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (two : count Q 4 = 2)
    {A B : Line} (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (many : 8 ≤ count Q 3)
    (low : ∀ p ∈ (A ∪ B)ᶜ, 3 * (degree Q p + hits (layer Q (A ∪ B)ᶜ 1) p) ≤
      8 + hits (layer Q (A ∪ B)ᶜ 3) p)
    {four : Bool} (catalogue : ∀ w, Admissible four w → ordered w → legal four w = true →
      EFLCritical.Colorable (decoded (SixCycles.whole (spec four w))) 12)
    (raw : let F := Q \ layer Q (A ∪ B)ᶜ 3
           ∃ (σ : Equiv.Perm (Fin 13)) (w : Word), Admissible four w ∧ legal four w = true ∧
             permFamily σ (insert A (insert B (tri F))) = decoded (fixed four w)) : Colorable Q := by
  let D := layer Q (A ∪ B)ᶜ 3
  let F := Q \ D
  let K := insert A (insert B (tri F))
  have sub : F ⊆ Q := sdiff_subset
  obtain ⟨fa,fb,lf,_,_,dis,_⟩ := eight_to_six lin ha hb a b meet many low
  obtain ⟨σ,w,ad,ok,norm⟩ := raw
  apply FreeColour.add_disjoint (F := F) (D := D) _ dis
  · have inc : K ⊆ F := insert_subset fa (insert_subset fb (filter_subset _ _))
    apply lift_word σ lf (fun L h => sz L (sub h)) inc _ norm ad ok catalogue
    intro L hl h3
    by_cases fourL : 4 ≤ L.card
    · have diff : A ≠ B := by rintro rfl; rw [inter_self,a] at meet; contradiction
      exact TwoAnchors.long_in_two_quad_core cap two (inc.trans sub) (mem_insert_self _ _)
        (mem_insert_of_mem (mem_insert_self _ _)) diff a b L (sub hl) fourL
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hl,by omega⟩))
  · intro L hl
    by_cases hd : L ∈ D
    · exact mem_union_right _ hd
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hl,hd⟩)

end EFL13M33Three.Outside
