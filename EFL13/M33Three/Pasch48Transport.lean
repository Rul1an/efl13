module
public import EFL13.M33Three.Pasch48Orbit
public import EFL13.M33Three.SixSingleAnchors
public import EFL13.M33Three.Quad99Row
@[expose] public section

namespace EFL13M33Three.Pasch48
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Finset

theorem physical_word {Q : Family} (lin : Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (many : 10 ≤ count Q 3)
    (low : ∀ p ∈ (A ∪ B)ᶜ, 3 * (degree Q p + hits (layer Q (A ∪ B)ᶜ 1) p) ≤
      10 + hits (layer Q (A ∪ B)ᶜ 3) p) :
    ∃ j ∈ SixAB.reps, ∃ d ∈ bank, ∃ σ : Equiv.Perm (Fin 13),
      permFamily σ (insert A (insert B (tri Q))) = decoded (fixed j d) := by
  let O := (A ∪ B)ᶜ
  let D := layer Q O 3
  let L := layer Q O 1
  let G := insert A (insert B L)
  have ne : A ≠ B := by rintro rfl; rw [inter_self,a] at meet; contradiction
  obtain ⟨num,four,six,point⟩ := six_cells_at_pasch lin ha hb a b meet (Or.inl rfl) many low
  obtain ⟨j,hj,σ,norm⟩ := SixSingles.normalize lin ha hb a b meet six (fun p hp => (point p hp).1)
  have mapO := NineMatch.exterior_map ne a b (G := G) (mem_insert_self _ _)
    (mem_insert_of_mem (mem_insert_self _ _)) hj σ norm
  have inc : D ⊆ Q := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have all (T) (h : T ∈ D) : T ⊆ O := by
    have sz : T.card = 3 := (mem_filter.mp (mem_filter.mp h).1).2
    have extSize : (O ∩ T).card = 3 := (mem_filter.mp h).2
    exact inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right (by omega))
  obtain ⟨d,hd,moved⟩ := exterior_word lin inc four (layer_facts lin ha hb a b meet).2.2.2
    (fun p hp => (point p hp).2) all σ mapO
  have dis : Disjoint L D := by
    apply disjoint_left.mpr
    intro T h1 h3
    have s1 : (O ∩ T).card = 1 := (mem_filter.mp h1).2
    have s3 : (O ∩ T).card = 3 := (mem_filter.mp h3).2
    omega
  have partition : L ∪ D = tri Q := by
    apply eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
    change (tri Q).card ≤ (L ∪ D).card
    rw [card_union_of_disjoint dis]
    change (tri Q).card = 10 at num
    change L.card = 6 at six
    change D.card = 4 at four
    omega
  refine ⟨j,hj,d,hd,σ,?_⟩
  rw [← partition]
  rw [← insert_union,← insert_union]
  have append (x y : List Nat) : decoded (x++y) = decoded x ∪ decoded y := by
    simp [decoded,image_union]
  unfold fixed
  rw [append,← norm,← moved]
  exact image_union _ _

theorem from_palette {Q : Family} (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (two : count Q 4 = 2)
    {A B : Line} (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (many : 10 ≤ count Q 3)
    (low : ∀ p ∈ (A ∪ B)ᶜ, 3 * (degree Q p + hits (layer Q (A ∪ B)ᶜ 1) p) ≤
      10 + hits (layer Q (A ∪ B)ᶜ 3) p)
    (palette : ∀ j ∈ SixAB.reps, ∀ d ∈ bank, EFLCritical.Colorable (decoded (ms j d)) 13) :
    Colorable Q := by
  obtain ⟨j,hj,d,hd,σ,norm⟩ := physical_word lin ha hb a b meet many low
  let K := insert A (insert B (tri Q))
  have sub : K ⊆ Q := insert_subset ha (insert_subset hb (filter_subset _ _))
  have diff : A ≠ B := by rintro rfl; rw [inter_self,a] at meet; contradiction
  have old := TwoAnchors.long_in_two_quad_core cap two sub (mem_insert_self _ _)
    (mem_insert_of_mem (mem_insert_self _ _)) diff a b
  have big (L) (hl : L ∈ Q) (h : 3 ≤ L.card) : L ∈ K := by
    by_cases four : 4 ≤ L.card
    · exact old L hl four
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hl,by omega⟩))
  obtain ⟨c,bound,proper⟩ := MaskCompletion.transfer σ _ lin sz sub big norm (palette j hj d hd)
  refine ⟨fun L => ⟨c L.val,bound _ L.property⟩,?_⟩
  intro L M ne meet same
  obtain ⟨x,xl,xm⟩ := meet
  exact proper _ L.property _ M.property (fun e => ne (Subtype.ext e)) ⟨x,mem_inter.mpr ⟨xl,xm⟩⟩ (congrArg Fin.val same)
end EFL13M33Three.Pasch48
