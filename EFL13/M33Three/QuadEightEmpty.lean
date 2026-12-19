module
public import EFL13.M33Three.QuadEightDelete
public import EFL13.M33Three.FreeTransport
public import EFL13.M33Three.QuadSixABSplit
public import EFL13.M33Three.QuadSixABPhysical
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Finset

/-- All long lines of the six-triple family are represented by the quads and the
six occupied cells. The spare colour can therefore be used on both exterior triples. -/
theorem eight_empty_of_palette
    (palette : ∀ j ∈ SixAB.codes, Covers (decoded (SixAB.whole j)) ∧
      (∀ L : Line, 3 ≤ L.card → (L ∈ decoded (SixAB.anchors j) ↔ L ∈ decoded (SixAB.whole j))) ∧
      EFLCritical.Colorable (decoded (SixAB.whole j)) 12)
    {Q : Family} (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 4)
    (two : count Q 4 = 2) {A B : Line} (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (many : 8 ≤ count Q 3)
    (low : ∀ p ∈ (A ∪ B)ᶜ, 3 * (degree Q p + hits (layer Q (A ∪ B)ᶜ 1) p) ≤
      8 + hits (layer Q (A ∪ B)ᶜ 3) p)
    (sm : ∀ p ∈ (A ∪ B)ᶜ, degree Q p ≤ 2) : Colorable Q := by
  let O := (A ∪ B)ᶜ
  let D := layer Q O 3
  let F := Q \ D
  obtain ⟨fa,fb,lf,six,score,dis,_⟩ := eight_to_six lin ha hb a b meet many low
  change A ∈ F at fa
  change B ∈ F at fb
  change Linear F at lf
  change count F 3 = 6 at six
  have sub : F ⊆ Q := sdiff_subset
  have no (p) (hp : p ∈ O) : degree F p ≤ 1 := by
    have eq : degree F p + 1 = degree Q p := (score p hp).2
    have := sm p hp
    omega
  obtain large | ⟨_,singles,one⟩ := six_ab_split lf fa fb a b meet six.ge
  · obtain ⟨p,hp,big⟩ := large
    have := no p hp
    omega
  obtain ⟨j,hj,σ,norm⟩ := SixAB.six_ab_normal_form lf fa fb a b meet six singles one
  obtain ⟨cov,model,paint⟩ := palette j hj
  apply FreeColour.add_disjoint (F := F) (D := D) _ dis
  · refine FreeColour.from_long (K := insert A (insert B (tri F))) σ lf (fun L hl => sz L (sub hl))
      (insert_subset fa (insert_subset fb (filter_subset _ _))) ?_ cov ?_ paint
    · intro L hl h3
      by_cases triple : L.card = 3
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hl,triple⟩))
      have four : L.card = 4 := by have := cap L (sub hl); omega
      have ne : A ≠ B := by intro eq; rw [eq,inter_self,b] at meet; contradiction
      have inc : ({A,B} : Family) ⊆ Q.filter (·.card = 4) := insert_subset (mem_filter.mpr ⟨ha,a⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hb,b⟩))
      have eq := eq_of_subset_of_card_le inc (by change count Q 4 ≤ _; simp [ne,two])
      have inQ : L ∈ Q.filter (·.card = 4) := mem_filter.mpr ⟨sub hl,four⟩
      rw [← eq] at inQ
      rcases mem_insert.mp inQ with rfl | inB
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert.mpr (Or.inl (mem_singleton.mp inB)))
    · rw [norm]
      exact model
  · intro L hl
    by_cases hd : L ∈ D
    · exact mem_union_right _ hd
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hl,hd⟩)
end EFL13M33Three.Outside
