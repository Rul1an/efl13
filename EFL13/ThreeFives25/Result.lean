module
public import EFL13.ThreeFives25.Graph
public import EFL13.DrieVijven19
public import EFL13.F3Fives
public import EFL13.Critical
public import EFL13.M20.Telling
@[expose] public section

namespace EFLThreeFivesM25
open Finset EFL13Geometry

private theorem to_subtype {F : Family} (col : EFLCritical.Colorable F 13) :
    EFL13Completion.Colorable F := by
  obtain ⟨c, bound, proper⟩ := col
  refine ⟨fun L => ⟨c L.val, bound _ L.property⟩, ?_⟩
  intro L M ne meet eq
  obtain ⟨x,hx,hy⟩ := meet
  exact proper _ L.property _ M.property (fun e => ne (Subtype.ext e))
    ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩ (congrArg Fin.val eq)

private theorem from_subtype {F : Family} (col : EFL13Completion.Colorable F) :
    EFLCritical.Colorable F 13 := by
  classical
  obtain ⟨c, proper⟩ := col
  let color (L : Line) := if h : L ∈ F then (c ⟨L,h⟩).val else 0
  refine ⟨color, ?_, ?_⟩
  · intro a ha
    simp [color,ha]
  · intro a ha b hb ne meet eq
    obtain ⟨x,hx⟩ := meet
    apply proper ⟨a,ha⟩ ⟨b,hb⟩ (fun e => ne (congrArg Subtype.val e))
      ⟨x,mem_inter.mp hx⟩
    exact Fin.ext (by simpa [color,ha,hb] using eq)

def pairs (Q : Family) : Family := Q.filter (·.card = 2)
def nonpairs (Q : Family) : Family := Q.filter (3 ≤ ·.card)
def fives (Q : Family) : Family := Q.filter (·.card = 5)
def ranks (Q : Family) : Prop := ∀ L ∈ Q, L.card = 2 ∨ L.card = 3 ∨ L.card = 5

private theorem point_tally {Q : Family} (rk : ranks Q)
    (lin : Linear Q) (cover : Covers Q) (x : Fin 13) :
    deg (pairs Q) x + 2 * deg (nonpairs Q) x + 2 * deg (fives Q) x = 12 := by
  have size (L : Line) (hl : L ∈ Q) : 2 ≤ L.card := by
    rcases rk L hl with e | e | e <;> omega
  have w := EFLLeeg15.graadL ⟨size,lin,cover⟩ x
  change ∑ L ∈ incident Q x, (L.card - 1) = 12 at w
  have each (L : Line) (hl : L ∈ incident Q x) :
      L.card - 1 = (if L.card = 2 then 1 else 0) +
        (if 3 ≤ L.card then 2 else 0) + (if L.card = 5 then 2 else 0) := by
    rcases rk L (mem_filter.mp hl).1 with e | e | e <;> simp [e]
  rw [sum_congr rfl each,sum_add_distrib,sum_add_distrib,
    ← sum_filter,← sum_filter,← sum_filter,sum_const,sum_const,sum_const] at w
  have pp : (incident Q x).filter (·.card = 2) = incident (pairs Q) x := by
    ext L
    simp [incident,pairs,filter_filter,and_comm]
  have np : (incident Q x).filter (3 ≤ ·.card) = incident (nonpairs Q) x := by
    ext L
    simp [incident,nonpairs,filter_filter,and_comm]
  have fs : (incident Q x).filter (·.card = 5) = incident (fives Q) x := by
    ext L
    simp [incident,fives,filter_filter,and_comm]
  simpa [pp,np,fs,deg,nsmul_eq_mul,mul_comm 2] using w

private theorem one_end {Q : Family} (lin : Linear Q) (f3 : count Q 5 = 3)
    {x y : Fin 13} (ne : x ≠ y) : 1 ≤ deg (fives Q) x + deg (fives Q) y := by
  let T := fives Q
  let U := T.biUnion id
  have cT : T.card = 3 := f3
  have big := EFLF3.sum_card_le_union T (fun L hL M hM hne =>
    lin L (mem_filter.mp hL).1 M (mem_filter.mp hM).1 hne)
  have e : ∑ L ∈ T, L.card = ∑ _L ∈ T, 5 :=
    sum_congr rfl fun L hL => (mem_filter.mp hL).2
  rw [e,sum_const,nsmul_eq_mul,Nat.cast_id,cT] at big
  change 3 * 5 ≤ U.card + Nat.choose 3 2 at big
  have exact3 : Nat.choose 3 2 = 3 := by decide
  have cuff : ((univ : Line) \ U).card ≤ 1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have some : x ∈ U ∨ y ∈ U := by
    by_contra!
    have s : ({x,y} : Line) ⊆ univ \ U := insert_subset
      (mem_sdiff.mpr ⟨mem_univ _,this.1⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,this.2⟩))
    have b := card_le_card s
    rw [card_pair ne] at b
    omega
  have positive (z : Fin 13) (hz : z ∈ U) : 0 < deg T z := by
    obtain ⟨L,hL,hzL⟩ := mem_biUnion.mp hz
    exact card_pos.mpr ⟨L,mem_filter.mpr ⟨hL,hzL⟩⟩
  rcases some with xU | yU
  · have := positive x xU
    change 0 < deg (fives Q) x at this
    omega
  · have := positive y yU
    change 0 < deg (fives Q) y at this
    omega

private theorem neighbor_bound {H : Family} {L : Line} (hl : L ∈ H) :
    (EFLCritical.neighbors H L).card ≤ ∑ x ∈ L, ((incident H x).card - 1) := by
  have inc : EFLCritical.neighbors H L ⊆ L.biUnion (fun x => (incident H x).erase L) := by
    intro M hM
    obtain ⟨hm,x,hx⟩ := mem_filter.mp hM
    obtain ⟨xl,xm⟩ := mem_inter.mp hx
    obtain ⟨hne,hH⟩ := mem_erase.mp hm
    exact mem_biUnion.mpr ⟨x,xl,mem_erase.mpr ⟨hne,mem_filter.mpr ⟨hH,xm⟩⟩⟩
  have b := (card_le_card inc).trans card_biUnion_le
  have e : (∑ x ∈ L, ((incident H x).erase L).card) = ∑ x ∈ L, ((incident H x).card - 1) :=
    sum_congr rfl fun x hx => card_erase_of_mem (mem_filter.mpr ⟨hl,hx⟩)
  rwa [e] at b

private theorem deg_mono {G H : Family} (sub : G ⊆ H) (x : Fin 13) : deg G x ≤ deg H x :=
  card_le_card (filter_subset_filter _ sub)

private theorem local_upper {Q H : Family} (rk : ranks Q) (lin : Linear Q) (cover : Covers Q)
    (sub : H ⊆ Q) (x : Fin 13) :
    2 * deg H x + 2 * deg (fives Q) x ≤ 12 + deg (pairs H) x := by
  have inc : incident H x ⊆ incident (pairs H) x ∪ incident (nonpairs Q) x := by
    intro L hl
    obtain ⟨lh,lx⟩ := mem_filter.mp hl
    by_cases two : L.card = 2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨lh,two⟩,lx⟩)
    · have h : 3 ≤ L.card := by
        rcases rk L (sub lh) with e | e | e <;> omega
      exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨sub lh,h⟩,lx⟩)
  have bd := (card_le_card inc).trans (card_union_le _ _)
  change deg H x ≤ deg (pairs H) x + deg (nonpairs Q) x at bd
  have pair_sub : pairs H ⊆ pairs Q := filter_subset_filter _ sub
  have le := deg_mono pair_sub x
  have eq := point_tally rk lin cover x
  omega

private theorem light_pair_neighbors {Q H : Family} (rk : ranks Q) (lin : Linear Q) (cover : Covers Q)
    (f3 : count Q 5 = 3) (sub : H ⊆ Q) {x y : Fin 13} (ne : x ≠ y)
    (hl : ({x,y} : Line) ∈ H) (small : deg (pairs H) x + deg (pairs H) y ≤ 7) :
    (EFLCritical.neighbors H {x,y}).card ≤ 12 := by
  have b := neighbor_bound hl
  rw [sum_insert (by simpa using ne),sum_singleton] at b
  change _ ≤ (deg H x - 1) + (deg H y - 1) at b
  have gx : 0 < deg H x := card_pos.mpr ⟨{x,y},mem_filter.mpr ⟨hl,by simp⟩⟩
  have gy : 0 < deg H y := card_pos.mpr ⟨{x,y},mem_filter.mpr ⟨hl,by simp⟩⟩
  have ax := local_upper rk lin cover sub x
  have ay := local_upper rk lin cover sub y
  have some := one_end lin f3 ne
  omega

/-- At most nine pair lines can be peeled from the three-five, no-quad profile. -/
theorem three_fives_at_most_nine_pairs (Q : Family)
    (rk : ranks Q) (lin : Linear Q) (cover : Covers Q)
    (f3 : count Q 5 = 3) (p9 : count Q 2 ≤ 9) :
    EFL13Completion.Colorable Q := by
  apply to_subtype
  by_contra bad
  obtain ⟨H, sub, badH, _, critical⟩ := EFLCritical.critical_core Q bad
  have pg (A : Family) : PairGraph (pairs A) := fun _ h => (mem_filter.mp h).2
  have pd (x : Fin 13) : deg (pairs Q) x % 2 = 0 := by
    have := point_tally rk lin cover x
    omega
  have upper := upper_six (pg Q) p9 pd
  have subPairs : pairs H ⊆ pairs Q := filter_subset_filter _ sub
  by_cases some : (pairs H).Nonempty
  · have little : (pairs H).card ≤ 9 := (card_le_card subPairs).trans p9
    obtain ⟨x,y,ne,hl,d⟩ := light_edge (pg H) little
      (fun z => (deg_mono subPairs z).trans (upper z)) some
    have hL := (mem_filter.mp hl).1
    have b := light_pair_neighbors rk lin cover f3 sub ne hL d
    have c := critical _ hL
    omega
  · have inc : H ⊆ nonpairs Q := by
      intro L hl
      have lq := sub hl
      have two : L.card ≠ 2 := fun e => some ⟨L,mem_filter.mpr ⟨hl,e⟩⟩
      have three : 3 ≤ L.card := by
        rcases rk L lq with e | e | e <;> omega
      exact mem_filter.mpr ⟨lq,three⟩
    have nonRank (L : Line) (hL : L ∈ nonpairs Q) : L.card = 3 ∨ L.card = 5 := by
      obtain ⟨lq,large⟩ := mem_filter.mp hL
      rcases rk L lq with e | e | e <;> omega
    have fivesEq : (nonpairs Q).filter (·.card = 5) = fives Q := by
      ext L
      simp only [nonpairs,fives,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
    have f3' : count (nonpairs Q) 5 = 3 := by rw [count,fivesEq]; exact f3
    have con : Linear (nonpairs Q) := fun L hL M hM ne =>
      lin L (mem_filter.mp hL).1 M (mem_filter.mp hM).1 ne
    have col := three_fives_triples_colorable con nonRank f3'
    exact badH (EFLCritical.restrict inc (from_subtype col))

/-- The exact twenty-five-line length profile p9/t13/q0/f3. -/
theorem m25_p9_t13_q0_f3_colorable (Q : Family)
    (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q) (cover : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (p9 : count Q 2 = 9) (_t13 : count Q 3 = 13)
    (q0 : count Q 4 = 0) (f3 : count Q 5 = 3) : EFL13Completion.Colorable Q := by
  apply three_fives_at_most_nine_pairs Q ?_ lin cover f3 (by omega)
  intro L hl
  have no : L.card ≠ 4 := by
    intro e
    have pop : 0 < count Q 4 := card_pos.mpr ⟨L,mem_filter.mpr ⟨hl,e⟩⟩
    omega
  have := size L hl
  have := cap L hl
  omega

end EFLThreeFivesM25
