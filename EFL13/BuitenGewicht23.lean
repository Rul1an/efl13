module
public import EFL13.ReservePeel
public import EFL13.AnkerBuren
@[expose] public section

namespace EFL13Geometry
open Finset
variable {Q A : Family} {F : Line}

private def star (A : Family) (x : Fin 13) : Family := A.filter (fun L => x ∈ L)

private theorem anchor_weight (h : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (cF : F.card = 5)
    {x : Fin 13} (hx : x ∈ F) : ∑ L ∈ star (Q.erase F) x, (L.card - 1) = 8 := by
  have fmem : F ∈ star Q x := mem_filter.mpr ⟨hF,hx⟩
  have eq : (star Q x).erase F = star (Q.erase F) x := by
    ext L
    simp [star, and_assoc]
  have hw := EFLLeeg15.graadL h x
  change (∑ L ∈ star Q x, (L.card - 1)) = 12 at hw
  have e := sum_erase_add (star Q x) (fun L : Line => L.card - 1) fmem
  rw [eq, hw, cF] at e
  omega

private def atRank (A : Family) (k : Nat) : Family := A.filter (fun L => L.card = k)

private def rowRank (A : Family) (x : Fin 13) (k : Nat) : Family :=
  atRank (star A x) k

private theorem sum_rank {A : Family} (bounds : ∀ L ∈ A, 2 ≤ L.card ∧ L.card ≤ 4)
    (w : Nat → Nat) :
    ∑ L ∈ A, w L.card = (atRank A 2).card * w 2 +
      (atRank A 3).card * w 3 + (atRank A 4).card * w 4 := by
  have one (L : Line) (hL : L ∈ A) :
      w L.card = (if L.card = 2 then w 2 else 0) +
        (if L.card = 3 then w 3 else 0) + (if L.card = 4 then w 4 else 0) := by
    obtain ⟨hl,hu⟩ := bounds L hL
    interval_cases L.card <;> simp
  rw [sum_congr rfl one, sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter,
    ← sum_filter, sum_const, sum_const, sum_const]
  simp [atRank, nsmul_eq_mul]

private def exterior (Q : Family) (F : Line) := (Q.erase F).filter (fun L => Disjoint L F)
private def anchored (Q : Family) (F : Line) := (Q.erase F).filter (fun L => ¬ Disjoint L F)

private theorem row_star_eq (x : Fin 13) (hx : x ∈ F) :
    star (anchored Q F) x = star (Q.erase F) x := by
  ext L
  simp only [star, anchored, mem_filter]
  exact ⟨fun ⟨⟨h,_⟩,hxL⟩ => ⟨h,hxL⟩,
    fun ⟨h,hxL⟩ => ⟨⟨h,fun dis => disjoint_left.mp dis hxL hx⟩,hxL⟩⟩

private theorem anchored_sum (lin : Linear Q) (hF : F ∈ Q) (w : Line → Nat) :
    (∑ x ∈ F, ∑ L ∈ star (anchored Q F) x, w L) = ∑ L ∈ anchored Q F, w L := by
  have swap : (∑ x ∈ F, ∑ L ∈ star (anchored Q F) x, w L) =
      ∑ L ∈ anchored Q F, (F ∩ L).card * w L := by
    simp only [star,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl (fun L _ => ?_)
    rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,Nat.cast_id]
  rw [swap]
  refine sum_congr rfl (fun L hL => ?_)
  obtain ⟨hL,meet⟩ := mem_filter.mp hL
  obtain ⟨hne,hQ⟩ := mem_erase.mp hL
  have le := lin F hF L hQ hne.symm
  obtain ⟨x,hxL,hxF⟩ := not_disjoint_iff.mp meet
  have pos := card_pos.mpr ⟨x,mem_inter.mpr ⟨hxF,hxL⟩⟩
  have eq : (F ∩ L).card = 1 := by omega
  rw [eq,one_mul]

private theorem rowRank_sum (lin : Linear Q) (hF : F ∈ Q) (k : Nat) :
    (∑ x ∈ F, (rowRank (anchored Q F) x k).card) = (atRank (anchored Q F) k).card := by
  have eq (S : Family) :
      (atRank S k).card = ∑ L ∈ S, (if L.card = k then 1 else 0) := by
    rw [← sum_filter]
    simp [atRank]
  simp only [rowRank,eq]
  exact anchored_sum lin hF _

private theorem row_arithmetic (h : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (cF : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4) {x : Fin 13} (hx : x ∈ F) :
    let A := anchored Q F
    (star A x).card = (rowRank A x 2).card + (rowRank A x 3).card + (rowRank A x 4).card ∧
    (rowRank A x 2).card + 2*(rowRank A x 3).card + 3*(rowRank A x 4).card = 8 := by
  let S := star (anchored Q F) x
  have b : ∀ L ∈ S, 2 ≤ L.card ∧ L.card ≤ 4 :=
    fun L hL => rk L (mem_filter.mp (mem_filter.mp hL).1).1
  have eq := sum_rank b (fun _ => 1)
  have w := sum_rank b (fun k => k - 1)
  have total : ∑ L ∈ S, (L.card - 1) = 8 := by
    rw [show S = star (Q.erase F) x from row_star_eq x hx,anchor_weight h hF cF hx]
  change _ ∧ _
  constructor
  · simpa [S,rowRank] using eq
  · change _ = (rowRank (anchored Q F) x 2).card * 1 + (rowRank (anchored Q F) x 3).card * 2 +
      (rowRank (anchored Q F) x 4).card * 3 at w
    omega

private theorem atRank_le (sub : A ⊆ Q) (k : Nat) : (atRank A k).card ≤ count Q k := by
  apply card_le_card
  intro L hL
  obtain ⟨ma,ca⟩ := mem_filter.mp hL
  exact mem_filter.mpr ⟨sub ma,ca⟩

private theorem convert (col : EFLCritical.Colorable Q 13) : EFL13Completion.Colorable Q := by
  obtain ⟨c,bound,proper⟩ := col
  refine ⟨fun L => ⟨c L.val,bound _ L.property⟩, ?_⟩
  intro L M ne meet eq
  obtain ⟨x,hx,hy⟩ := meet
  exact proper _ L.property _ M.property (fun e => ne (Subtype.ext e))
    ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩ (congrArg Fin.val eq)
private theorem split_around (Q : Family) (F : Line) :
    anchored Q F ∪ exterior Q F = Q.erase F ∧ Disjoint (anchored Q F) (exterior Q F) := by
  constructor
  · ext L
    simp only [anchored, exterior, mem_union, mem_filter]
    tauto
  · rw [disjoint_left]
    exact fun L hL hM => (mem_filter.mp hL).2 (mem_filter.mp hM).2

private theorem outer_le (h : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (cF : F.card = 5)
    (budget : ∑ L ∈ Q.erase F, (L.card - 1) ≤ 43) :
    (∑ L ∈ exterior Q F, (L.card - 1)) ≤ 3 := by
  have inward := anchored_sum h.linear hF (fun L => L.card - 1)
  have w : (∑ x ∈ F, ∑ L ∈ star (anchored Q F) x, (L.card - 1)) = 40 := by
    rw [sum_congr rfl (fun x hx => by
      rw [row_star_eq x hx, anchor_weight h hF cF hx]),sum_const,cF]
    rfl
  have e := sum_union (split_around Q F).2 (f := fun L : Line => L.card - 1)
  rw [(split_around Q F).1,← inward,w] at e
  omega

private theorem outside_pair_few (g : EFLLeeg15.Lineair Q) (cF : F.card = 5)
    (cE : (exterior Q F).card ≤ 3) {P : Line} (pE : P ∈ exterior Q F) (p2 : P.card = 2) :
    (EFLCritical.neighbors Q P).card ≤ 12 := by
  let A := anchored Q F
  let E := exterior Q F
  have hit (L : Line) (hL : L ∈ A) : ¬ Disjoint L F := (mem_filter.mp hL).2
  have subA : A ⊆ Q := (filter_subset _ _).trans (erase_subset _ _)
  have incl : EFLCritical.neighbors Q P ⊆ P.biUnion (star A) ∪ E.erase P := by
    intro L hL
    obtain ⟨le,x,hx⟩ := mem_filter.mp hL
    obtain ⟨hne,hQ⟩ := mem_erase.mp le
    obtain ⟨hxP,hxL⟩ := mem_inter.mp hx
    have nf : L ≠ F := fun he => disjoint_left.mp (mem_filter.mp pE).2 hxP (he ▸ hxL)
    have hpart : L ∈ A ∪ E := by
      change L ∈ anchored Q F ∪ exterior Q F
      rw [(split_around Q F).1]
      exact mem_erase.mpr ⟨nf,hQ⟩
    rcases mem_union.mp hpart with a | e
    · exact mem_union_left _ (mem_biUnion.mpr ⟨x,hxP,mem_filter.mpr ⟨a,hxL⟩⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨hne,e⟩)
  have each (x : Fin 13) (hx : x ∈ P) : (star A x).card ≤ 5 := by
    have outside : x ∉ F := fun hxF => disjoint_left.mp (mem_filter.mp pE).2 hx hxF
    have d := EFLReserveRows.row_outside g subA hit outside
    rwa [cF] at d
  have b := (card_le_card incl).trans (card_union_le (P.biUnion (star A)) (E.erase P))
  have ineq := (card_biUnion_le (s := P) (t := star A)).trans (sum_le_sum each)
  have out := card_erase_of_mem pE
  change (E.erase P).card = E.card - 1 at out
  change E.card ≤ 3 at cE
  rw [sum_const,p2] at ineq
  change (P.biUnion (star A)).card ≤ 10 at ineq
  omega

/-- If the weight outside a five-point line is at most three, all exterior
pairs have degree at most twelve. Reserve one colour for the anchor and
the at most one other long exterior line. With at most five pairs and
six quads the remaining anchored family has a twelve-colouring. -/
theorem five_small_exterior_reserve_colorable (size : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : Linear Q) (cover : Covers Q) (hF : F ∈ Q) (cF : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4)
    (budget : ∑ L ∈ Q.erase F, (L.card - 1) ≤ 43)
    (p5 : count Q 2 ≤ 5) (q6 : count Q 4 ≤ 6) : EFL13Completion.Colorable Q := by
  let g : EFLLeeg15.Lineair Q := ⟨size,lin,cover⟩
  let A := anchored Q F
  let E := exterior Q F
  let X := E.filter (fun L => 3 ≤ L.card)
  let R := insert F X
  have subA : A ⊆ Q.erase F := filter_subset _ _
  have subAQ : A ⊆ Q := subA.trans (erase_subset _ _)
  have subE : E ⊆ Q.erase F := filter_subset _ _
  have subEQ : E ⊆ Q := subE.trans (erase_subset _ _)
  have hit (L : Line) (hL : L ∈ A) : ¬ Disjoint L F := (mem_filter.mp hL).2
  have extWeight : ∑ L ∈ E, (L.card - 1) ≤ 3 := outer_le g hF cF budget
  have ec : E.card ≤ 3 := by
    have b : ∑ _L ∈ E, 1 ≤ ∑ L ∈ E, (L.card - 1) := by
      apply sum_le_sum
      intro L hL
      have := size L (subEQ hL)
      omega
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at b
    omega
  have xc : X.card ≤ 1 := by
    have b : ∑ _L ∈ X, 2 ≤ ∑ L ∈ X, (L.card - 1) := by
      apply sum_le_sum
      intro L hL
      have := (mem_filter.mp hL).2
      omega
    have c : ∑ L ∈ X, (L.card - 1) ≤ ∑ L ∈ E, (L.card - 1) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    rw [sum_const,nsmul_eq_mul,Nat.cast_id] at b
    omega
  have rem : (A ∪ R) \ R = A := by
    ext L
    simp only [mem_sdiff,mem_union]
    constructor
    · exact fun ⟨h,n⟩ => h.resolve_right n
    · intro a
      refine ⟨Or.inl a,?_⟩
      intro b
      rcases mem_insert.mp b with rfl | bx
      · exact notMem_erase _ _ (subA a)
      · exact disjoint_left.mp (split_around Q F).2 a (mem_filter.mp bx).1
  have reserve : ∀ L ∈ R, ∀ M ∈ R, L ≠ M → Disjoint L M := by
    intro L hL M hM ne
    rcases mem_insert.mp hL with rfl | xL
    · rcases mem_insert.mp hM with rfl | xM
      · exact (ne rfl).elim
      · exact ((mem_filter.mp (mem_filter.mp xM).1).2).symm
    · rcases mem_insert.mp hM with rfl | xM
      · exact (mem_filter.mp (mem_filter.mp xL).1).2
      · have incl : ({L,M} : Family) ⊆ X := insert_subset xL (singleton_subset_iff.mpr xM)
        have b := card_le_card incl
        rw [card_pair ne] at b
        omega
  let high := F.filter (fun x => 5 ≤ (star A x).card)
  have ar (x : Fin 13) (hx : x ∈ F) :
      (star A x).card = (rowRank A x 2).card + (rowRank A x 3).card + (rowRank A x 4).card ∧
      (rowRank A x 2).card + 2*(rowRank A x 3).card + 3*(rowRank A x 4).card = 8 :=
    row_arithmetic g hF cF rk hx
  have pmax (x : Fin 13) : (rowRank A x 2).card ≤ 5 :=
    (atRank_le (show star A x ⊆ Q from (filter_subset _ _).trans subAQ) 2).trans p5
  have max_row (x : Fin 13) (hx : x ∈ F) : (star A x).card ≤ 6 := by
    obtain ⟨a,b⟩ := ar x hx
    have := pmax x
    omega
  have pair_high (x : Fin 13) (hx : x ∈ high) : 2 ≤ (rowRank A x 2).card := by
    obtain ⟨hxF,hx5⟩ := mem_filter.mp hx
    obtain ⟨a,b⟩ := ar x hxF
    omega
  have high_two : high.card ≤ 2 := by
    have lo := sum_le_sum pair_high
    rw [sum_const,nsmul_eq_mul,Nat.cast_id] at lo
    have hi := sum_le_sum_of_subset_of_nonneg (filter_subset (fun x => 5 ≤ (star A x).card) F)
      (f := fun x => (rowRank A x 2).card) (fun _ _ _ => Nat.zero_le _)
    change (∑ x ∈ high, (rowRank A x 2).card) ≤ _ at hi
    have total : ∑ x ∈ F, (rowRank A x 2).card ≤ 5 := by
      rw [rowRank_sum lin hF]
      exact (atRank_le subAQ 2).trans p5
    omega
  have fewT : (high.biUnion (fun x => rowRank A x 3)).card ≤ 6 := by
    have three (x : Fin 13) (hx : x ∈ high) : (rowRank A x 3).card ≤ 3 := by
      have b := (ar x (mem_filter.mp hx).1).2
      have := pair_high x hx
      omega
    have b := card_biUnion_le.trans (sum_le_sum three)
    rw [sum_const,nsmul_eq_mul,Nat.cast_id] at b
    omega
  let S := atRank A 4 ∪ high.biUnion (fun x => rowRank A x 3)
  have few : S.card ≤ 12 := by
    exact (card_union_le _ _).trans (Nat.add_le_add ((atRank_le subAQ 4).trans q6) fewT)
  have core_col : EFLCritical.Colorable (A ∪ R) 13 := by
    apply EFLReservePeel.reserve_colour (k := 12) reserve few
    intro L hL deg
    rw [rem] at hL deg
    obtain ⟨lo,hi⟩ := rk L (subA hL)
    by_cases c4 : L.card = 4
    · exact mem_union_left _ (mem_filter.mpr ⟨hL,c4⟩)
    obtain ⟨x,hxL,hxF⟩ := not_disjoint_iff.mp (hit L hL)
    have d := EFLReserveRows.anchored_neighbors (H := A) g hF cF subA hit hL hxF hxL
    have no : (EFLCritical.neighbors A L \ A) = ∅ := by
      apply sdiff_eq_empty_iff_subset.mpr
      exact fun M hM => (mem_erase.mp (mem_filter.mp hM).1).2
    rw [no,card_empty,add_zero] at d
    change (EFLCritical.neighbors A L).card ≤ (star A x).card - 1 + 4*(L.card-1) at d
    have mx := max_row x hxF
    have c3 : L.card = 3 := by omega
    have hh : x ∈ high := mem_filter.mpr ⟨hxF,by omega⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,hh,mem_filter.mpr ⟨mem_filter.mpr ⟨hL,hxL⟩,c3⟩⟩)
  apply convert
  by_contra bad
  obtain ⟨H, sub, badH, _, critical⟩ := EFLCritical.critical_core Q bad
  have incl : H ⊆ A ∪ R := by
    intro L hL
    by_cases eq : L = F
    · subst L
      exact mem_union_right _ (mem_insert_self _ _)
    have fill : L ∈ A ∪ E := by
      change L ∈ anchored Q F ∪ exterior Q F
      rw [(split_around Q F).1]
      exact mem_erase.mpr ⟨eq,sub hL⟩
    rcases mem_union.mp fill with a | e
    · exact mem_union_left _ a
    · by_cases long : 3 ≤ L.card
      · exact mem_union_right _ (mem_insert_of_mem (mem_filter.mpr ⟨e,long⟩))
      · have sz := size L (sub hL)
        have bound := outside_pair_few g cF ec e (by omega)
        have subN : EFLCritical.neighbors H L ⊆ EFLCritical.neighbors Q L := by
          intro M hM
          obtain ⟨he,hm⟩ := mem_filter.mp hM
          obtain ⟨ne,hMH⟩ := mem_erase.mp he
          exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,sub hMH⟩,hm⟩
        have b := (card_le_card subN).trans bound
        have hc := critical L hL
        omega
  exact badH (EFLCritical.restrict incl core_col)

private theorem five_small_exterior_of_counts (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cover : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (p5 : count Q 2 ≤ 5) (q6 : count Q 4 ≤ 6) (f1 : count Q 5 = 1)
    (budget : count Q 2 + count Q 3 + count Q 4 + 1 = Q.card →
      count Q 2 + 2 * count Q 3 + 3 * count Q 4 ≤ 43) :
    EFL13Completion.Colorable Q := by
  obtain ⟨F,hF⟩ := card_eq_one.mp f1
  obtain ⟨hQ,cF⟩ := mem_filter.mp (hF ▸ mem_singleton_self F)
  have rk (L : Line) (hL : L ∈ Q.erase F) : 2 ≤ L.card ∧ L.card ≤ 4 := by
    obtain ⟨ne,hQ⟩ := mem_erase.mp hL
    refine ⟨size L hQ, ?_⟩
    have := cap L hQ
    by_contra hn
    have hm : L ∈ Q.filter (fun L => L.card = 5) := mem_filter.mpr ⟨hQ,by omega⟩
    rw [hF,mem_singleton] at hm
    exact ne hm
  have rem (k : Nat) (ne : k ≠ 5) : (atRank (Q.erase F) k).card = count Q k := by
    change _ = (Q.filter (fun L => L.card = k)).card
    congr 1
    ext L
    by_cases eq : L = F
    · subst L
      simp [atRank,cF,Ne.symm ne]
    · simp [atRank,eq]
  have tally := sum_rank rk (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at tally
  rw [card_erase_of_mem hQ,rem 2 (by decide),rem 3 (by decide),rem 4 (by decide)] at tally
  have pos := card_pos.mpr ⟨F,hQ⟩
  have b := budget (by omega)
  refine five_small_exterior_reserve_colorable size lin cover hQ cF rk ?_ p5 q6
  rw [sum_rank rk (fun k => k - 1),rem 2 (by decide),rem 3 (by decide),rem 4 (by decide)]
  omega

/-- Direct structural proof for the m=22 profile, with the same inputs as
the separately certified catalogue theorem. -/
theorem m22_p5_t11_q5_f1_colorable (size : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : Linear Q) (cover : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (p5 : count Q 2 = 5) (q5 : count Q 4 = 5) (f1 : count Q 5 = 1) (m22 : Q.card = 22) :
    EFL13Completion.Colorable Q := by
  apply five_small_exterior_of_counts size lin cover cap (Nat.le_of_eq p5) (by omega) f1
  intro count_eq
  omega

theorem m23_p5_t13_q4_f1_colorable (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cover : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (p5 : count Q 2 = 5) (t13 : count Q 3 = 13) (q4 : count Q 4 = 4) (f1 : count Q 5 = 1) :
    EFL13Completion.Colorable Q := by
  exact five_small_exterior_of_counts size lin cover cap (Nat.le_of_eq p5) (by omega) f1
    (fun _ => by omega)


end EFL13Geometry
