module
public import EFL13.QuadDeficit
@[expose] public section

namespace EFLQuadDeficit
open Finset EFL13Geometry EFLF3 EFLShortQuadNine EFLThreeFivesM25

private theorem degrees {Q : Family} : (∑ x : Fin 13, degree Q x) = 4 * count Q 4 := by
  have eq := double_count (quads Q) (fun _ => 1)
  have each (L : Line) (hl : L ∈ quads Q) : ∑ _x ∈ L, 1 = 4 := by
    simpa using (mem_filter.mp hl).2
  rw [sum_congr rfl each,sum_const,nsmul_eq_mul,Nat.cast_id] at eq
  simpa [degree,count,quads,mul_comm] using eq

private theorem star_split {Q : Family} (rk : kinds Q) (x : Fin 13) :
    (star Q x).card = deg (Q.filter (·.card = 2)) x + degree Q x := by
  have eql : star Q x = incident (Q.filter (·.card = 2)) x ∪ star (quads Q) x := by
    ext L
    simp only [EFLShortQuadNine.star,incident,quads,mem_union,mem_filter]
    constructor
    · rintro ⟨hl,hit⟩
      rcases rk L hl with a|b
      · exact Or.inl ⟨⟨hl,a⟩,hit⟩
      · exact Or.inr ⟨⟨hl,b⟩,hit⟩
    · rintro (⟨⟨hl,_⟩,hit⟩|⟨⟨hl,_⟩,hit⟩) <;> exact ⟨hl,hit⟩
  have dis : Disjoint (incident (Q.filter (·.card = 2)) x) (star (quads Q) x) := by
    apply disjoint_left.mpr
    intro L a b
    have := (mem_filter.mp (mem_filter.mp a).1).2
    have := (mem_filter.mp (mem_filter.mp b).1).2
    omega
  rw [eql,card_union_of_disjoint dis]
  rfl

private theorem pair_bound {S : Family} {x y : Fin 13} (h : ({x,y} : Line) ∈ S) :
    (nbrs S {x,y}).card + 2 ≤ (star S x).card + (star S y).card := by
  have sub : nbrs S {x,y} ⊆ (star S x).erase {x,y} ∪ (star S y).erase {x,y} := by
    intro M hm
    obtain ⟨ms,ne,z,hz⟩ := mem_filter.mp hm
    obtain ⟨zin,zm⟩ := mem_inter.mp hz
    rcases mem_insert.mp zin with rfl | s
    · exact mem_union_left _ (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨ms,zm⟩⟩)
    · obtain rfl := mem_singleton.mp s
      exact mem_union_right _ (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨ms,zm⟩⟩)
  have b := (card_le_card sub).trans (card_union_le _ _)
  have ax : {x,y} ∈ star S x := mem_filter.mpr ⟨h,by simp⟩
  have ay : {x,y} ∈ star S y := mem_filter.mpr ⟨h,by simp⟩
  rw [card_erase_of_mem ax,card_erase_of_mem ay] at b
  have := card_pos.mpr ⟨_,ax⟩
  have := card_pos.mpr ⟨_,ay⟩
  omega

/-- Ten or more four-point lines and ordinary pairs admit a 13-colouring. -/
theorem color (Q : Family) (rk : kinds Q) (lin : Linear Q) (cover : Covers Q)
    (many : 10 ≤ count Q 4) : EFL13Completion.Colorable Q := by
  classical
  apply subtype_colour
  apply colour_of_degenerate
  intro S sub non
  let e (x : Fin 13) := 4 - degree Q x
  have bd := degree_le_four rk lin cover
  have can (x : Fin 13) : e x + degree Q x = 4 := by
    dsimp [e]
    have := bd x
    omega
  have total : (∑ x, e x) + 4 * count Q 4 = 52 := by
    rw [← degrees,← sum_add_distrib]
    simp [can]
  let P := S.filter (·.card = 2)
  have part (x : Fin 13) : (star S x).card ≤ deg P x + degree Q x := by
    rw [star_split (Q:=S) (fun L hl => rk L (sub hl))]
    exact Nat.add_le_add_left (card_le_card (filter_subset_filter _ (filter_subset_filter _ sub))) _
  by_cases pop : P.Nonempty
  · have limit (x : Fin 13) : deg P x ≤ 3 * e x := by
      have m : deg P x ≤ deg (Q.filter (·.card = 2)) x :=
        card_le_card (filter_subset_filter _ (filter_subset_filter _ sub))
      have t := point_tally rk lin cover x
      have s := star_split rk x
      have := can x
      omega
    obtain ⟨x,y,_ne,mem,small⟩ := light (fun _ hl => (mem_filter.mp hl).2) pop e (by omega) limit
    change deg P x + deg P y ≤ 6 + e x + e y at small
    have h := (mem_filter.mp mem).1
    refine ⟨{x,y},h,?_⟩
    have := pair_bound h
    have := part x
    have := part y
    have := can x
    have := can y
    omega
  · obtain ⟨L,hl⟩ := non
    have inc : S ⊆ quads Q := by
      intro M hm
      rcases rk M (sub hm) with a|b
      · exact (pop ⟨M,mem_filter.mpr ⟨hm,a⟩⟩).elim
      · exact mem_filter.mpr ⟨sub hm,b⟩
    have n : nbrs S L ⊆ S.erase L := fun M hm =>
      mem_erase.mpr ⟨(mem_filter.mp hm).2.1,(mem_filter.mp hm).1⟩
    have b := card_le_card n
    rw [card_erase_of_mem hl] at b
    have s : S.card ≤ count Q 4 := card_le_card inc
    exact ⟨L,hl,by omega⟩

end EFLQuadDeficit
