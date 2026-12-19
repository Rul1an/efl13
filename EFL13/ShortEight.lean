module
public import EFL13.ShortNine.Kernel
@[expose] public section

namespace EFLShortEight
open Finset EFL13Geometry EFLF3 EFLShortQuadNine

private theorem nbrs_sum {Q : Family} {L : Line} (hl : L ∈ Q) :
    (nbrs Q L).card ≤ ∑ x ∈ L, ((star Q x).card - 1) := by
  have inc : nbrs Q L ⊆ L.biUnion (fun x => (star Q x).erase L) := by
    intro M hM
    obtain ⟨hm,ne,x,hx⟩ := mem_filter.mp hM
    obtain ⟨xl,xm⟩ := mem_inter.mp hx
    exact mem_biUnion.mpr ⟨x,xl,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hm,xm⟩⟩⟩
  have b := (card_le_card inc).trans card_biUnion_le
  have e : (∑ x ∈ L, ((star Q x).erase L).card) = ∑ x ∈ L, ((star Q x).card - 1) :=
    sum_congr rfl (fun x hx => card_erase_of_mem (mem_filter.mpr ⟨hl,hx⟩))
  rwa [e] at b

private theorem nbrs_mono {Q S : Family} (sub : S ⊆ Q) (L : Line) :
    nbrs S L ⊆ nbrs Q L :=
  fun _ h => mem_filter.mpr ⟨sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩

private theorem nbrs_le {S : Family} (L : Line) : (nbrs S L).card ≤ S.card :=
  card_le_card (filter_subset _ _)

private theorem pair_places {L : Line} (two : L.card = 2) {x : Fin 13} (hx : x ∈ L) :
    ∃ y, y ≠ x ∧ L = {x,y} := by
  obtain ⟨y,hy⟩ := card_eq_one.mp (show (L.erase x).card = 1 by rw [card_erase_of_mem hx,two])
  have hy' : y ∈ L.erase x := hy ▸ mem_singleton_self y
  exact ⟨y,ne_of_mem_erase hy',by rw [← insert_erase hx,hy]⟩

private theorem small_pair {S : Family} {x y : Fin 13} (ne : x ≠ y)
    (hl : ({x,y} : Line) ∈ S) (bd : (star S x).card + (star S y).card ≤ 14) :
    (nbrs S {x,y}).card ≤ 12 := by
  have h := nbrs_sum hl
  rw [sum_insert (by simpa using ne),sum_singleton] at h
  have hx : 1 ≤ (star S x).card := card_pos.mpr ⟨{x,y},mem_filter.mpr ⟨hl,by simp⟩⟩
  have hy : 1 ≤ (star S y).card := card_pos.mpr ⟨{x,y},mem_filter.mpr ⟨hl,by simp⟩⟩
  omega

private def pairsAt (S : Family) (x : Fin 13) : Family :=
  (star S x).filter (·.card = 2)

private theorem low_pairs {Q S : Family}
    (bad : ∀ a b : Fin 13, ({a,b} : Line) ∈ S → a ≠ b → degree Q a + degree Q b ≤ 4)
    {x : Fin 13} (dx : degree Q x = 2) (small : (atMostTwo Q).card ≤ 5) :
    (pairsAt S x).card ≤ 4 := by
  have other (L : Line) (hl : L ∈ pairsAt S x) :
      ∃ y, y ≠ x ∧ L = {x,y} ∧ y ∈ atMostTwo Q := by
    obtain ⟨h,c⟩ := mem_filter.mp hl
    obtain ⟨ls,hx⟩ := mem_filter.mp h
    obtain ⟨y,ne,eq⟩ := pair_places c hx
    have sc := bad x y (eq ▸ ls) ne.symm
    exact ⟨y,ne,eq,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  choose! y hy using other
  have b : (pairsAt S x).card ≤ ((atMostTwo Q).erase x).card := by
    apply card_le_card_of_injOn y
    · intro L hl
      exact mem_erase.mpr ⟨(hy L hl).1,(hy L hl).2.2⟩
    · intro L hl M hm eq
      rw [(hy L hl).2.1,(hy M hm).2.1,eq]
  have hx2 : x ∈ atMostTwo Q := mem_filter.mpr ⟨mem_univ _,by omega⟩
  rw [card_erase_of_mem hx2] at b
  omega

def kindsWithTriple (Q : Family) : Prop := ∀ L ∈ Q, L.card = 2 ∨ L.card = 3 ∨ L.card = 4

private def triples (Q : Family) : Family := Q.filter (·.card = 3)
private def long (Q : Family) : Family := Q.filter (fun L => 3 ≤ L.card)

private theorem degree_point {Q : Family} (rk : kindsWithTriple Q) (lin : Linear Q)
    (cover : Covers Q) (x : Fin 13) :
    (star Q x).card + 2 * degree Q x ≤ 12 := by
  have g : EFLLeeg15.Lineair Q := ⟨fun L l => by rcases rk L l with h | h | h <;> omega,lin,cover⟩
  have w := EFLLeeg15.graadL g x
  change (∑ L ∈ star Q x, (L.card - 1)) = 12 at w
  have each (L : Line) (hL : L ∈ star Q x) :
      1 + (if L.card = 4 then 2 else 0) ≤ L.card - 1 := by
    rcases rk L (mem_filter.mp hL).1 with h | h | h <;> simp [h]
  have b := sum_le_sum each
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    Nat.cast_id,Nat.cast_id,mul_one] at b
  have e : (star Q x).filter (·.card = 4) = star (quads Q) x := by
    ext L
    simp only [EFLShortQuadNine.star,quads,mem_filter]
    tauto
  rw [e,w] at b
  change (star Q x).card + degree Q x * 2 ≤ 12 at b
  omega

private theorem low_star {Q S : Family} (rk : kindsWithTriple Q) (sub : S ⊆ Q)
    (t1 : count Q 3 ≤ 1) {x : Fin 13} (dx : degree Q x = 2)
    (few : (pairsAt S x).card ≤ 4) : (star S x).card ≤ 7 := by
  have incl : star S x ⊆ (pairsAt S x ∪ star (quads Q) x) ∪ triples Q := by
    intro L h
    obtain ⟨ls,lx⟩ := mem_filter.mp h
    rcases rk L (sub ls) with two | three | four
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,two⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨sub ls,three⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨sub ls,four⟩,lx⟩))
  have a := (card_le_card incl).trans (card_union_le _ _)
  have b := card_union_le (pairsAt S x) (star (quads Q) x)
  change _ ≤ (pairsAt S x).card + degree Q x at b
  change _ ≤ _ + count Q 3 at a
  omega

private theorem long_count {Q : Family} (rk : kindsWithTriple Q)
    (q8 : count Q 4 ≤ 8) (t1 : count Q 3 ≤ 1) : (long Q).card ≤ 9 := by
  have sub : long Q ⊆ quads Q ∪ triples Q := by
    intro L l
    obtain ⟨m,c⟩ := mem_filter.mp l
    rcases rk L m with h | h | h
    · omega
    · exact mem_union_right _ (mem_filter.mpr ⟨m,h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨m,h⟩)
  have b := (card_le_card sub).trans (card_union_le _ _)
  change _ ≤ count Q 4 + count Q 3 at b
  omega

private theorem long_neighbors {Q S : Family} (rk : kindsWithTriple Q) (sub : S ⊆ Q)
    (ql : (long Q).card ≤ 9) {v : Fin 13}
    (pairsThrough : ∀ L ∈ S, L.card = 2 → v ∈ L)
    {L : Line} (ls : L ∈ S) (lo : 3 ≤ L.card) (avoids : v ∉ L) :
    (nbrs S L).card ≤ 12 := by
  have hq : L ∈ long Q := mem_filter.mpr ⟨sub ls,lo⟩
  have inc : nbrs S L ⊆ (long Q).erase L ∪ L.image (fun x => ({x,v} : Line)) := by
    intro M hm
    obtain ⟨ms,ne,⟨x,hx⟩⟩ := mem_filter.mp hm
    obtain ⟨xl,xm⟩ := mem_inter.mp hx
    by_cases two : M.card = 2
    · have vm := pairsThrough M ms two
      have xv : x ≠ v := fun e => avoids (e ▸ xl)
      have s : ({x,v} : Line) ⊆ M := insert_subset xm (singleton_subset_iff.mpr vm)
      have e : ({x,v} : Line) = M := eq_of_subset_of_card_le s (by rw [two,card_pair xv])
      exact mem_union_right _ (mem_image.mpr ⟨x,xl,e⟩)
    · have hi : 3 ≤ M.card := by rcases rk M (sub ms) with h | h | h <;> omega
      exact mem_union_left _ (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨sub ms,hi⟩⟩)
  have b := (card_le_card inc).trans (card_union_le _ _)
  have c := card_image_le (s := L) (f := fun x => ({x,v} : Line))
  rw [card_erase_of_mem hq] at b
  have hi : L.card ≤ 4 := by rcases rk L (sub ls) with h | h | h <;> omega
  omega

theorem short_eight_degenerate {Q : Family} (rk : kindsWithTriple Q) (lin : Linear Q)
    (cover : Covers Q) (q8 : count Q 4 ≤ 8) (t1 : count Q 3 ≤ 1)
    (fewLow : (low Q).card ≤ 1) (fewTwo : (atMostTwo Q).card ≤ 5) : Degenerate 12 Q := by
  intro S sub hs
  by_cases good : ∃ x y : Fin 13, ({x,y} : Line) ∈ S ∧ x ≠ y ∧
      5 ≤ degree Q x + degree Q y
  · obtain ⟨x,y,h,ne,d⟩ := good
    have a := degree_point rk lin cover x
    have b := degree_point rk lin cover y
    exact ⟨{x,y},h,(card_le_card (nbrs_mono sub _)).trans (small_pair ne (sub h) (by omega))⟩
  have bad (a b : Fin 13) (h : ({a,b} : Line) ∈ S) (ne : a ≠ b) :
      degree Q a + degree Q b ≤ 4 := by
    by_contra!
    exact good ⟨a,b,h,ne,by omega⟩
  have ql := long_count rk q8 t1
  by_cases med : ∃ x y : Fin 13, ({x,y} : Line) ∈ S ∧ x ≠ y ∧
      2 ≤ degree Q x ∧ 2 ≤ degree Q y
  · obtain ⟨x,y,h,ne,lo,hi⟩ := med
    have bd := bad _ _ h ne
    have dx : degree Q x = 2 := by omega
    have dy : degree Q y = 2 := by omega
    have a := low_star rk sub t1 dx (low_pairs bad dx fewTwo)
    have b := low_star rk sub t1 dy (low_pairs bad dy fewTwo)
    exact ⟨{x,y},h,small_pair ne h (by omega)⟩
  have meetLow (L : Line) (ls : L ∈ S) (lc : L.card = 2) :
      (L ∩ low Q).Nonempty := by
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp lc
    by_cases hx : x ∈ low Q
    · exact ⟨x,mem_inter.mpr ⟨by simp,hx⟩⟩
    by_cases hy : y ∈ low Q
    · exact ⟨y,mem_inter.mpr ⟨by simp,hy⟩⟩
    have a : 2 ≤ degree Q x := by
      by_contra!
      exact hx (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    have b : 2 ≤ degree Q y := by
      by_contra!
      exact hy (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    exact (med ⟨x,y,ls,ne,a,b⟩).elim
  by_cases noLow : low Q = ∅
  · have inc : S ⊆ long Q := by
      intro L ls
      by_cases h : L.card = 2
      · have d := meetLow L ls h
        simp [noLow] at d
      · have hi : 3 ≤ L.card := by rcases rk L (sub ls) with c | c | c <;> omega
        exact mem_filter.mpr ⟨sub ls,hi⟩
    have b : S.card ≤ 9 := (card_le_card inc).trans ql
    obtain ⟨L,ls⟩ := hs
    exact ⟨L,ls,by have := nbrs_le (S := S) L; omega⟩
  have one : (low Q).card = 1 := by
    have p := card_pos.mpr (nonempty_iff_ne_empty.mpr noLow)
    omega
  obtain ⟨v,hv⟩ := card_eq_one.mp one
  have through (L : Line) (ls : L ∈ S) (lc : L.card = 2) : v ∈ L := by
    obtain ⟨x,hx⟩ := meetLow L ls lc
    obtain ⟨lx,lo⟩ := mem_inter.mp hx
    have e : x = v := mem_singleton.mp (hv ▸ lo)
    exact e ▸ lx
  by_cases quadAway : ∃ L ∈ S, 3 ≤ L.card ∧ v ∉ L
  · obtain ⟨L,ls,lc,away⟩ := quadAway
    exact ⟨L,ls,long_neighbors rk sub ql through ls lc away⟩
  have inc : S ⊆ star Q v := by
    intro L ls
    refine mem_filter.mpr ⟨sub ls,?_⟩
    by_cases h : L.card = 2
    · exact through L ls h
    · have hi : 3 ≤ L.card := by rcases rk L (sub ls) with c | c | c <;> omega
      by_contra no
      exact quadAway ⟨L,ls,hi,no⟩
  have b := card_le_card inc
  have h := degree_point rk lin cover v
  obtain ⟨L,ls⟩ := hs
  exact ⟨L,ls,by have := nbrs_le (S := S) L; omega⟩

theorem short_eight_colorable {Q : Family} (rk : kindsWithTriple Q) (lin : Linear Q)
    (cover : Covers Q) (q8 : count Q 4 ≤ 8) (t1 : count Q 3 ≤ 1)
    (fewLow : (low Q).card ≤ 1) (fewTwo : (atMostTwo Q).card ≤ 5) :
    EFL13Completion.Colorable Q :=
  subtype_colour (colour_of_degenerate (short_eight_degenerate rk lin cover q8 t1 fewLow fewTwo))

private theorem total_degree_eight {Q : Family} (nq : count Q 4 = 8) :
    ∑ x : Fin 13, degree Q x = 32 := by
  have eq := double_count (quads Q) (fun _ => 1)
  have rhs : (∑ L ∈ quads Q, ∑ x ∈ L, 1) = 32 := by
    have e : ∑ L ∈ quads Q, ∑ x ∈ L, 1 = ∑ _L ∈ quads Q, 4 :=
      sum_congr rfl fun L hL => by simpa using (mem_filter.mp hL).2
    rw [e,sum_const,nsmul_eq_mul,Nat.cast_id]
    change count Q 4 * 4 = 32
    omega
  rw [rhs] at eq
  simpa [degree] using eq

private theorem local_intersections_eight {Q : Family} (lin : Linear Q) (nq : count Q 4 = 8)
    {L : Line} (hl : L ∈ quads Q) : ∑ x ∈ L, (degree Q x - 1) ≤ 7 := by
  let A := quads Q
  have one (x : Fin 13) (hx : x ∈ L) :
      degree Q x - 1 = (star (A.erase L) x).card := by
    have e : (star A x).erase L = star (A.erase L) x := by
      ext M
      simp [EFLShortQuadNine.star,and_assoc]
    have lm : L ∈ star A x := mem_filter.mpr ⟨hl,hx⟩
    rw [← e,card_erase_of_mem lm]
    rfl
  rw [sum_congr rfl one]
  have swap : (∑ x ∈ L, (star (A.erase L) x).card) = ∑ M ∈ A.erase L, (L ∩ M).card := by
    simp only [EFLShortQuadNine.star,card_eq_sum_ones,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun M _ => ?_
    rw [← sum_filter,filter_mem_eq_inter]
  rw [swap]
  have bd : ∑ M ∈ A.erase L, (L ∩ M).card ≤ ∑ _M ∈ A.erase L, 1 :=
    sum_le_sum fun M hM => lin L (mem_filter.mp hl).1 M
      (mem_filter.mp (mem_of_mem_erase hM)).1 (ne_of_mem_erase hM).symm
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_erase_of_mem hl] at bd
  change _ ≤ count Q 4 - 1 at bd
  omega

/-- If eight quads avoid one point, all twelve other points have quad degree two or three.
Exactly four have degree two. -/
theorem isolated_quad_point {Q : Family} (rk : kindsWithTriple Q) (lin : Linear Q)
    (cover : Covers Q) (q8 : count Q 4 = 8) {v : Fin 13} (hv : degree Q v = 0) :
    (low Q).card = 1 ∧ (atMostTwo Q).card = 5 := by
  let S := (univ : Line).erase v
  let d := degree Q
  let cost := fun x => d x * (d x - 1)
  have sizeS : S.card = 12 := by simp [S]
  have sumD : ∑ x ∈ S, d x = 32 := by
    have e := sum_erase_add (univ : Line) d (mem_univ v)
    change (∑ x ∈ S, d x) + degree Q v = _ at e
    rw [hv,add_zero] at e
    exact e.trans (total_degree_eight q8)
  have costLim : ∑ x ∈ S, cost x ≤ 56 := by
    have b := sum_le_sum (s := quads Q) (fun L l => local_intersections_eight lin q8 l)
    rw [local_total,sum_const,nsmul_eq_mul,Nat.cast_id] at b
    change (∑ x : Fin 13, cost x) ≤ count Q 4 * 7 at b
    rw [q8] at b
    exact (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans b
  have cmp (x : Fin 13) (_ : x ∈ S) : 4 * d x ≤ cost x + 6 := by
    have a := degree_point rk lin cover x
    have sub : star (quads Q) x ⊆ star Q x :=
      filter_subset_filter _ (filter_subset _ _)
    have b : d x ≤ (star Q x).card := card_le_card sub
    have bd : d x ≤ 4 := by change _ + 2 * d x ≤ 12 at a; omega
    change 4 * d x ≤ d x * (d x - 1) + 6
    interval_cases d x <;> decide
  have tight : (∑ x ∈ S, 4 * d x) = ∑ x ∈ S, (cost x + 6) := by
    have lower := sum_le_sum cmp
    rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,sizeS,sumD] at lower ⊢
    omega
  have each (x : Fin 13) (hx : x ∈ S) : d x = 2 ∨ d x = 3 := by
    have e := (sum_eq_sum_iff_of_le cmp).mp tight x hx
    have a := degree_point rk lin cover x
    have sub : star (quads Q) x ⊆ star Q x :=
      filter_subset_filter _ (filter_subset _ _)
    have b : d x ≤ (star Q x).card := card_le_card sub
    have bd : d x ≤ 4 := by change _ + 2 * d x ≤ 12 at a; omega
    change 4 * d x = d x * (d x - 1) + 6 at e
    interval_cases d x <;> first | decide | exact absurd e (by decide)
  have l : low Q = {v} := by
    ext x
    simp only [low,mem_filter,mem_univ,true_and,mem_singleton]
    by_cases h : x = v
    · simp [h,hv]
    · have e := each x (mem_erase.mpr ⟨h,mem_univ _⟩)
      change degree Q x = 2 ∨ degree Q x = 3 at e
      simp only [h,iff_false]
      omega
  let mid := fun (x : Fin 13) => if d x = 2 then 1 else 0
  have c4 : (S.filter (fun x => d x = 2)).card = 4 := by
    have e : ∑ x ∈ S, (d x + mid x) = ∑ _x ∈ S, 3 := by
      exact sum_congr rfl fun x hx => by rcases each x hx with h | h <;> simp [mid,h]
    rw [sum_add_distrib,sumD,show (∑ x ∈ S, mid x) =
      (S.filter (fun x => d x = 2)).card by simp [mid],
      sum_const,nsmul_eq_mul,Nat.cast_id,sizeS] at e
    omega
  have ident : atMostTwo Q = insert v (S.filter (fun x => d x = 2)) := by
    ext x
    by_cases h : x = v
    · simp [atMostTwo,h,hv]
    · have e := each x (mem_erase.mpr ⟨h,mem_univ _⟩)
      change degree Q x = 2 ∨ degree Q x = 3 at e
      rcases e with e | e <;> simp [atMostTwo,S,d,h,e]
  have no : v ∉ S.filter (fun x => d x = 2) := fun h =>
    (mem_erase.mp (mem_filter.mp h).1).1 rfl
  rw [l,card_singleton,ident,card_insert_of_notMem no,c4]
  decide

theorem m36_eight_quads_with_isolated_point {Q : Family} (rk : kindsWithTriple Q)
    (lin : Linear Q) (cover : Covers Q) (q8 : count Q 4 = 8) (t1 : count Q 3 = 1)
    (isolated : ∃ v, degree Q v = 0) : EFL13Completion.Colorable Q := by
  obtain ⟨v,hv⟩ := isolated
  obtain ⟨lo,mid⟩ := isolated_quad_point rk lin cover q8 hv
  exact short_eight_colorable rk lin cover q8.le t1.le lo.le mid.le

private theorem degree_point_exact {Q : Family} (rk : kindsWithTriple Q) (lin : Linear Q)
    (cover : Covers Q) (x : Fin 13) :
    (star Q x).card + 2 * degree Q x + (star (triples Q) x).card = 12 := by
  have g : EFLLeeg15.Lineair Q := ⟨fun L l => by rcases rk L l with h | h | h <;> omega,lin,cover⟩
  have w := EFLLeeg15.graadL g x
  change (∑ L ∈ star Q x, (L.card - 1)) = 12 at w
  have each (L : Line) (hL : L ∈ star Q x) :
      L.card - 1 = (1 + if L.card = 4 then 2 else 0) + (if L.card = 3 then 1 else 0) := by
    rcases rk L (mem_filter.mp hL).1 with h | h | h <;> simp [h]
  rw [sum_congr rfl each,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,
    sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,
    Nat.cast_id,Nat.cast_id,Nat.cast_id,mul_one,mul_one] at w
  have ef (k : Nat) : (star Q x).filter (·.card = k) = star (Q.filter (·.card = k)) x := by
    ext L
    simp only [EFLShortQuadNine.star,mem_filter]
    tauto
  rw [ef 4,ef 3] at w
  change (star Q x).card + degree Q x * 2 + (star (triples Q) x).card = 12 at w
  omega

private theorem point_split_le {Q S : Family} (rk : kindsWithTriple Q) (sub : S ⊆ Q)
    (x : Fin 13) :
    (star S x).card ≤ (pairsAt S x).card + degree Q x + (star (triples Q) x).card := by
  have inc : star S x ⊆ pairsAt S x ∪ star (quads Q) x ∪ star (triples Q) x := by
    intro L h
    obtain ⟨l,m⟩ := mem_filter.mp h
    rcases rk L (sub l) with c | c | c
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,c⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨sub l,c⟩,m⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨sub l,c⟩,m⟩))
  exact (card_le_card inc).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

/-- The non-isolated degree pattern with at most seven points of quad degree two. -/
theorem short_eight_nonisolated_seven {Q : Family} (rk : kindsWithTriple Q) (lin : Linear Q)
    (cover : Covers Q) (q8 : count Q 4 = 8) (t1 : count Q 3 ≤ 1)
    (nonlow : ∀ x, 2 ≤ degree Q x) (fewTwo : (atMostTwo Q).card ≤ 7) :
    EFL13Completion.Colorable Q := by
  apply subtype_colour
  apply colour_of_degenerate
  intro S sub hs
  by_contra no
  push Not at no
  let D := atMostTwo Q
  let A := D.filter (fun x => 8 ≤ (star S x).card)
  have dn (x : Fin 13) : x ∈ D ↔ degree Q x = 2 := by
    change x ∈ univ.filter (fun x => degree Q x ≤ 2) ↔ _
    simp only [mem_filter,mem_univ,true_and]
    have := nonlow x
    omega
  have mono_star (x : Fin 13) : (star S x).card ≤ (star Q x).card :=
    card_le_card (filter_subset_filter _ sub)
  have pairsum {x y : Fin 13} (h : ({x,y} : Line) ∈ S) (ne : x ≠ y) :
      15 ≤ (star S x).card + (star S y).card := by
    by_contra! hsmall
    exact (not_lt_of_ge (small_pair ne h (by omega))) (no _ h)
  have pairD {x y : Fin 13} (h : ({x,y} : Line) ∈ S) (ne : x ≠ y) :
      x ∈ D ∧ y ∈ D := by
    have bd := pairsum h ne
    have bx := degree_point rk lin cover x
    have byy := degree_point rk lin cover y
    have dx := nonlow x
    have dy := nonlow y
    have mx := mono_star x
    have my := mono_star y
    exact ⟨(dn x).2 (by omega),(dn y).2 (by omega)⟩
  have dcap {x : Fin 13} (hx : x ∈ D) : (star S x).card ≤ 8 := by
    have bx := degree_point rk lin cover x
    have dx := (dn x).1 hx
    have mx := mono_star x
    omega
  have la {x y : Fin 13} (h : ({x,y} : Line) ∈ S) (ne : x ≠ y) :
      x ∈ A ∨ y ∈ A := by
    have bd := pairsum h ne
    obtain ⟨hx,hy⟩ := pairD h ne
    change x ∈ D.filter _ ∨ y ∈ D.filter _
    simp [hx,hy]
    omega
  have neighbor_set (x : Fin 13) (T : Line)
      (hp : ∀ y, x ≠ y → ({x,y} : Line) ∈ S → y ∈ T) :
      pairsAt S x ⊆ T.image (fun y => ({x,y} : Line)) := by
    intro L h
    obtain ⟨ls,c⟩ := mem_filter.mp h
    obtain ⟨ls,xl⟩ := mem_filter.mp ls
    obtain ⟨y,ne,eq⟩ := pair_places c xl
    exact mem_image.mpr ⟨y,hp y ne.symm (eq ▸ ls),eq.symm⟩
  have full {x : Fin 13} (ax : x ∈ A) :
      D.card = 7 ∧ ∀ y ∈ D, x ≠ y → ({x,y} : Line) ∈ S := by
    obtain ⟨xd,cap⟩ := mem_filter.mp ax
    have dx := (dn x).1 xd
    have e := degree_point_exact rk lin cover x
    have m := mono_star x
    have zero : (star (triples Q) x).card = 0 := by omega
    have lo := point_split_le rk sub x
    have lower : 6 ≤ (pairsAt S x).card := by omega
    let B := (D.erase x).image (fun y => ({x,y} : Line))
    have incl : pairsAt S x ⊆ B := neighbor_set x (D.erase x) fun y ne h =>
      mem_erase.mpr ⟨ne.symm,(pairD h ne).2⟩
    have b : B.card ≤ D.card - 1 := by
      exact card_image_le.trans (card_erase_of_mem xd).le
    have cc := card_le_card incl
    have ub : D.card ≤ 7 := fewTwo
    have eq := eq_of_subset_of_card_le incl (show B.card ≤ (pairsAt S x).card by omega)
    refine ⟨by omega,fun y hy ne => ?_⟩
    have mem : ({x,y} : Line) ∈ B := mem_image.mpr ⟨y,mem_erase.mpr ⟨ne.symm,hy⟩,rfl⟩
    have p : ({x,y} : Line) ∈ pairsAt S x := eq ▸ mem
    exact (mem_filter.mp (mem_filter.mp p).1).1
  have aNonempty : A.Nonempty := by
    by_cases ex : ∃ L ∈ S, L.card = 2
    · obtain ⟨L,hL,c⟩ := ex
      obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp c
      exact (la hL ne).elim (fun h => ⟨x,h⟩) (fun h => ⟨y,h⟩)
    · obtain ⟨L,hL⟩ := hs
      have inc : S ⊆ long Q := by
        intro M hM
        have n : M.card ≠ 2 := fun c => ex ⟨M,hM,c⟩
        have a := rk M (sub hM)
        exact mem_filter.mpr ⟨sub hM,by omega⟩
      have b := (card_le_card inc).trans (long_count rk q8.le t1)
      have bb := nbrs_le (S := S) L
      have cc := no _ hL
      omega
  obtain ⟨x,ax⟩ := aNonempty
  have Dx := (mem_filter.mp ax).1
  obtain ⟨d7,allx⟩ := full ax
  have sep {a b : Fin 13} (aa : a ∈ A) (bd : b ∈ D) (ne : a ≠ b) :
      Disjoint (star (quads Q) a) (star (quads Q) b) := by
    apply disjoint_left.mpr
    intro M ma mb
    have edge := sub ((full aa).2 b bd ne)
    have mem := (mem_filter.mp ma).1
    have c := (mem_filter.mp mem).2
    have lm : ({a,b} : Line) ≠ M := by
      intro e
      rw [← e,card_pair ne] at c
      omega
    have ij := lin _ edge _ (mem_filter.mp mem).1 lm
    have inc : ({a,b} : Line) ⊆ ({a,b} : Line) ∩ M := by
      intro z hz
      have zb : z ∈ M := by
        rcases mem_insert.mp hz with rfl | z
        · exact (mem_filter.mp ma).2
        · exact (mem_singleton.mp z).symm ▸ (mem_filter.mp mb).2
      exact mem_inter.mpr ⟨hz,zb⟩
    have k := card_le_card inc
    rw [card_pair ne] at k
    omega
  have quad_limit (R : Line) (rd : R ⊆ D)
      (ap : (↑R : Set (Fin 13)).PairwiseDisjoint (star (quads Q))) :
      R.card ≤ 4 := by
    have bo : R.biUnion (star (quads Q)) ⊆ quads Q := by
      intro L l
      obtain ⟨v,_,h⟩ := mem_biUnion.mp l
      exact (mem_filter.mp h).1
    have be := card_le_card bo
    rw [card_biUnion ap] at be
    change ∑ y ∈ R, degree Q y ≤ count Q 4 at be
    rw [sum_congr rfl (fun y hy => (dn y).1 (rd hy)),sum_const,nsmul_eq_mul,q8] at be
    change R.card * 2 ≤ 8 at be
    omega
  have sa : A ⊆ D := filter_subset _ _
  have ub := quad_limit A sa fun a aa b bb ne => sep aa (sa bb) ne
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (D \ A).card by rw [card_sdiff_of_subset sa,d7]; omega)
  obtain ⟨yd,ya⟩ := mem_sdiff.mp hy
  have ne : x ≠ y := fun e => ya (e ▸ ax)
  have xy := allx y yd ne
  have ds := pairsum xy ne
  have y7 : 7 ≤ (star S y).card := by have := dcap Dx; omega
  have split := point_split_le rk sub y
  have ty : (star (triples Q) y).card ≤ 1 :=
    (card_le_card (filter_subset _ _)).trans t1
  have dy := (dn y).1 yd
  have lb : 4 ≤ (pairsAt S y).card := by omega
  have reach := neighbor_set y A (fun z ne h => (la h ne).resolve_left ya)
  have b := (card_le_card reach).trans card_image_le
  have four : 4 ≤ A.card := lb.trans b
  have bound := quad_limit (insert y A) (insert_subset yd sa) (by
    intro a ha b hb ne
    change a ∈ insert y A at ha
    change b ∈ insert y A at hb
    rcases mem_insert.mp ha with aa | aa
    · subst a
      rcases mem_insert.mp hb with bb | bb
      · exact (ne bb.symm).elim
      · exact (sep bb yd ne.symm).symm
    · rcases mem_insert.mp hb with bb | bb
      · subst b
        exact sep aa yd ne
      · exact sep aa (sa bb) ne)
  rw [card_insert_of_notMem ya] at bound
  omega

/-- For each quad, the intersecting and disjoint other quads account for its seven partners. -/
private theorem local_disjoint_quad_count {Q : Family} (lin : Linear Q) (q8 : count Q 4 = 8)
    {L : Line} (hl : L ∈ quads Q) :
    (∑ x ∈ L, (degree Q x - 1)) + ((quads Q).filter (Disjoint L)).card = 7 := by
  let A := quads Q
  have one (x : Fin 13) (hx : x ∈ L) :
      degree Q x - 1 = (star (A.erase L) x).card := by
    have e : (star A x).erase L = star (A.erase L) x := by
      ext M
      simp [EFLShortQuadNine.star,and_assoc]
    have lm : L ∈ star A x := mem_filter.mpr ⟨hl,hx⟩
    rw [← e,card_erase_of_mem lm]
    rfl
  rw [sum_congr rfl one]
  have swap : (∑ x ∈ L, (star (A.erase L) x).card) = ∑ M ∈ A.erase L, (L ∩ M).card := by
    simp only [EFLShortQuadNine.star,card_eq_sum_ones,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun M _ => ?_
    rw [← sum_filter,filter_mem_eq_inter]
  rw [swap]
  have same : A.filter (Disjoint L) = (A.erase L).filter (Disjoint L) := by
    ext M
    have ne (h : Disjoint L M) : M ≠ L := by
      rintro rfl
      have e := disjoint_self.mp h
      have sz := (mem_filter.mp hl).2
      rw [e] at sz
      change (∅ : Line).card = 4 at sz
      rw [card_empty] at sz
      omega
    simp only [mem_filter,mem_erase]
    exact ⟨fun h => ⟨⟨ne h.2,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  rw [show quads Q = A from rfl,same,card_filter,← sum_add_distrib]
  have v (M : Line) (hm : M ∈ A.erase L) :
      (L ∩ M).card + (if Disjoint L M then 1 else 0) = 1 := by
    have b := lin L (mem_filter.mp hl).1 M
      (mem_filter.mp (mem_of_mem_erase hm)).1 (ne_of_mem_erase hm).symm
    by_cases h : Disjoint L M
    · simp [h,disjoint_iff_inter_eq_empty.mp h]
    · have hp := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp h)
      simp only [h,ite_false,add_zero]
      omega
  rw [sum_congr rfl v,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_erase_of_mem hl]
  change count Q 4 - 1 = 7
  omega

/-- At most six ordered disjoint quad pairs, hence at most three holes
in the simple intersection graph of the eight quads. -/
theorem ordered_quad_holes_le_six {Q : Family} (rk : kindsWithTriple Q) (lin : Linear Q)
    (cover : Covers Q) (q8 : count Q 4 = 8) :
    (∑ L ∈ quads Q, ((quads Q).filter (Disjoint L)).card) ≤ 6 := by
  have tally := total_degree_eight q8
  have local_bound (x : Fin 13) : 4 * degree Q x ≤ degree Q x * (degree Q x - 1) + 6 := by
    have a := degree_point rk lin cover x
    have sub : star (quads Q) x ⊆ star Q x :=
      filter_subset_filter _ (filter_subset _ _)
    have b : degree Q x ≤ (star Q x).card := card_le_card sub
    have bd : degree Q x ≤ 4 := by omega
    interval_cases degree Q x <;> decide
  have lo := sum_le_sum (s := (univ : Line)) (fun x _ => local_bound x)
  rw [← mul_sum,tally,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at lo
  change 128 ≤ _ + 78 at lo
  have eq := sum_congr (s₁ := quads Q) rfl (fun L hL => local_disjoint_quad_count lin q8 hL)
  rw [sum_add_distrib,local_total,sum_const,nsmul_eq_mul,Nat.cast_id] at eq
  change _ + _ = count Q 4 * 7 at eq
  omega

end EFLShortEight
