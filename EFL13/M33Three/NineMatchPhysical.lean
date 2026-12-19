module
public import EFL13.M33Three.NineMatchFrame
@[expose] public section

namespace EFL13M33Three.NineMatch
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Finset

/-- Apply any proof of the four normalized matching domains to the original space,
including its arbitrary two-point lines. -/
theorem physical_of_palette
    (painted : ∀ {j p a}, j ∈ SixAB.reps → p ∈ pairings (List.range 6) → a ∈ choices j p →
      CoreSol (decoded (whole j a)))
    {Q : Family} (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (two : count Q 4 = 2)
    {A B : Line} (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (many : 9 ≤ count Q 3)
    (low : ∀ p ∈ (A ∪ B)ᶜ, degree Q p + hits (layer Q (A ∪ B)ᶜ 1) p ≤ 3)
    (small : ∀ p ∈ (A ∪ B)ᶜ, degree Q p ≤ 2) : Colorable Q := by
  obtain ⟨j,hj,p,hp,add,hadd,σ,norm⟩ := physical_catalogue lin ha hb a b meet many low small
  let G := insert A (insert B (tri Q))
  have sub : G ⊆ Q := insert_subset ha (insert_subset hb (filter_subset _ _))
  have ne : A ≠ B := by intro eq; rw [eq,inter_self,b] at meet; contradiction
  have large (T : Line) (ht : T ∈ Q) (h3 : 3 ≤ T.card) : T ∈ G := by
    by_cases tri_ : T.card = 3
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨ht,tri_⟩))
    have four : T.card = 4 := by have := cap T ht; omega
    have incl : ({A,B} : Family) ⊆ Q.filter (·.card = 4) :=
      insert_subset (mem_filter.mpr ⟨ha,a⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hb,b⟩))
    have eq := eq_of_subset_of_card_le incl (by change count Q 4 ≤ _; simp [ne,two])
    have h : T ∈ Q.filter (·.card = 4) := mem_filter.mpr ⟨ht,four⟩
    rw [← eq] at h
    rcases mem_insert.mp h with rfl | h
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl (mem_singleton.mp h)))
  apply colorable_of_permFamily σ
  apply finish_long hj (painted hj hp hadd)
  · intro S hs T ht diff
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hs
    obtain ⟨V,hv,rfl⟩ := mem_image.mp ht
    simpa only [← map_inter,card_map] using lin U hu V hv (fun eq => diff (eq ▸ rfl))
  · intro T ht
    obtain ⟨S,hS,rfl⟩ := mem_image.mp ht
    simpa using sz S hS
  · rw [← norm]
    exact image_mono _ sub
  · intro T ht h3
    obtain ⟨S,hS,rfl⟩ := mem_image.mp ht
    rw [← norm]
    exact mem_image_of_mem _ (large S hS (by simpa using h3))

end EFL13M33Three.NineMatch
