module
public import EFL13.ReservePeel
public import EFL13.AnkerBuren
@[expose] public section

namespace EFL13M24FiveQuads
open Finset EFL13Geometry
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

private theorem colour_of_almost_clique {H S : Family}
    (few : S.card ≤ 13)
    (miss : S.card = 13 → ∃ L ∈ S, ∃ M ∈ S, L ≠ M ∧ Disjoint L M)
    (hard : ∀ L ∈ H, 12 ≤ (EFLCritical.neighbors H L).card → L ∈ S) :
    EFLCritical.Colorable H 12 := by
  by_contra bad
  obtain ⟨B, sub, badB, _, deg⟩ := EFLCritical.critical_core H bad
  have inside : B ⊆ S := by
    intro L hl
    have incl : EFLCritical.neighbors B L ⊆ EFLCritical.neighbors H L := by
      intro A ha
      obtain ⟨m,hit⟩ := mem_filter.mp ha
      obtain ⟨ne,hA⟩ := mem_erase.mp m
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,sub hA⟩,hit⟩
    exact hard L (sub hl) ((deg L hl).trans (card_le_card incl))
  have large := EFLCritical.lt_card_of_bad B badB
  have hcard : S.card = 13 := by have := card_le_card inside; omega
  have eq : B = S := eq_of_subset_of_card_le inside (by omega)
  obtain ⟨L, hL, M, hM, ne, apart⟩ := miss hcard
  subst B
  have small : EFLCritical.neighbors S L ⊆ (S.erase L).erase M := by
    intro U hU
    obtain ⟨um, hit⟩ := mem_filter.mp hU
    refine mem_erase.mpr ⟨?_, um⟩
    intro same
    subst U
    obtain ⟨x, hx⟩ := hit
    exact disjoint_left.mp apart (mem_inter.mp hx).1 (mem_inter.mp hx).2
  have m : M ∈ S.erase L := mem_erase.mpr ⟨ne.symm,hM⟩
  have b := card_le_card small
  rw [card_erase_of_mem m, card_erase_of_mem hL, hcard] at b
  have := deg L hL
  omega

private theorem reserve_from_color {A R : Family}
    (apart : ∀ L ∈ R, ∀ M ∈ R, L ≠ M → Disjoint L M)
    (hrem : (A ∪ R) \ R = A) (color : EFLCritical.Colorable A 12) :
    EFLCritical.Colorable (A ∪ R) 13 := by
  rw [← hrem] at color
  obtain ⟨col,bound,proper⟩ := color
  let c (L : Line) := if L ∈ R then 12 else col L
  refine ⟨c, ?_, ?_⟩
  · intro L hl
    by_cases h : L ∈ R
    · simp [c,h]
    · have b := bound L (mem_sdiff.mpr ⟨hl,h⟩)
      simp [c,h]; omega
  · intro L hl M hm ne meet
    by_cases a : L ∈ R <;> by_cases b : M ∈ R
    · obtain ⟨x,hx⟩ := meet
      obtain ⟨xl,xm⟩ := mem_inter.mp hx
      exact False.elim (disjoint_left.mp (apart L a M b ne) xl xm)
    · have low := bound M (mem_sdiff.mpr ⟨hm,b⟩)
      simp [c,a,b]; omega
    · have low := bound L (mem_sdiff.mpr ⟨hl,a⟩)
      simp [c,a,b]; omega
    · simpa [c,a,b] using proper L (mem_sdiff.mpr ⟨hl,a⟩) M (mem_sdiff.mpr ⟨hm,b⟩) ne meet

private theorem two_anchor_triples_apart (h : EFLLeeg15.Lineair Q)
    (hF : F ∈ Q) {x y : Fin 13}
    (hx : x ∈ F) (hy : y ∈ F) (ne : x ≠ y)
    {L : Line} (hL : L ∈ rowRank (anchored Q F) x 3)
    (three : 3 ≤ (rowRank (anchored Q F) y 3).card) :
    ∃ M ∈ rowRank (anchored Q F) y 3, L ≠ M ∧ Disjoint L M := by
  have unpack {z : Fin 13} {N : Line} (hN : N ∈ rowRank (anchored Q F) z 3) :
      N ∈ Q ∧ N ≠ F ∧ z ∈ N ∧ N.card = 3 := by
    obtain ⟨hrow,n3⟩ := mem_filter.mp hN
    obtain ⟨ha,zn⟩ := mem_filter.mp hrow
    obtain ⟨he,_⟩ := mem_filter.mp ha
    obtain ⟨nf,nq⟩ := mem_erase.mp he
    exact ⟨nq,nf,zn,n3⟩
  obtain ⟨lq,lf,xl,l3⟩ := unpack hL
  have yl : y ∉ L := fun yl => lf (EFLLeeg15.uniekL h lq hF ne xl yl hx hy)
  by_contra! no
  have meets (M : Line) (hm : M ∈ rowRank (anchored Q F) y 3) : ∃ z, z ∈ L ∧ z ∈ M := by
    have different : L ≠ M := fun eq => yl (eq ▸ (unpack hm).2.2.1)
    exact not_disjoint_iff.mp (no M hm different)
  choose! w hw using meets
  have inj : (rowRank (anchored Q F) y 3).card ≤ (L.erase x).card := by
    apply card_le_card_of_injOn w
    · intro M hm
      obtain ⟨mq,mf,ym,_⟩ := unpack hm
      have wx : w M ≠ x := fun e => mf (EFLLeeg15.uniekL h mq hF ne (e ▸ (hw M hm).2) ym hx hy)
      exact mem_erase.mpr ⟨wx,(hw M hm).1⟩
    · intro M hm N hn e
      obtain ⟨mq,_,ym,_⟩ := unpack hm
      obtain ⟨nq,_,yn,_⟩ := unpack hn
      have ny : w M ≠ y := fun eq => yl (eq ▸ (hw M hm).1)
      exact EFLLeeg15.uniekL h mq nq ny (hw M hm).2 ym (e ▸ (hw N hn).2) yn
  rw [card_erase_of_mem xl,l3] at inj
  omega

private theorem five_quads_anchor_colorable (size : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : Linear Q) (cover : Covers Q) (hF : F ∈ Q) (cF : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4)
    (budget : ∑ L ∈ Q.erase F, (L.card - 1) ≤ 43)
    (p8 : count Q 2 ≤ 8) (q5 : count Q 4 = 5) : EFL13Completion.Colorable Q := by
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
  -- A high row costs at least two pairs plus one per quad. Its triples
  -- cost at least two cross pairs and its quads three.
  have high_bounds (x : Fin 13) (hx : x ∈ high) :
      2 + (rowRank A x 4).card ≤ (rowRank A x 2).card ∧
      (rowRank A x 3).card + 2 * (rowRank A x 4).card ≤ 3 := by
    obtain ⟨hxF,hx5⟩ := mem_filter.mp hx
    obtain ⟨a,b⟩ := ar x hxF
    omega
  let nQ := (atRank A 4).card
  let hQ := ∑ x ∈ high, (rowRank A x 4).card
  let hT := ∑ x ∈ high, (rowRank A x 3).card
  have highSub : high ⊆ F := filter_subset _ _
  have qa_max : nQ ≤ 5 := (atRank_le subAQ 4).trans q5.le
  have qa_min : 4 ≤ nQ := by
    have x4 : atRank E 4 ⊆ X := by
      intro L hL
      exact mem_filter.mpr ⟨(mem_filter.mp hL).1, by rw [(mem_filter.mp hL).2]; decide⟩
    have ce := (card_le_card x4).trans xc
    have cover4 : atRank Q 4 ⊆ atRank A 4 ∪ atRank E 4 := by
      intro L hl
      obtain ⟨lq,l4⟩ := mem_filter.mp hl
      have ne : L ≠ F := fun e => by rw [e,cF] at l4; omega
      have mem : L ∈ A ∪ E := by
        change L ∈ anchored Q F ∪ exterior Q F
        rw [(split_around Q F).1]
        exact mem_erase.mpr ⟨ne,lq⟩
      rcases mem_union.mp mem with a | b
      · exact mem_union_left _ (mem_filter.mpr ⟨a,l4⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨b,l4⟩)
    have b := (card_le_card cover4).trans (card_union_le _ _)
    change count Q 4 ≤ nQ + (atRank E 4).card at b
    omega
  have hp_bound : 2 * high.card + hQ ≤ 8 := by
    have b := sum_le_sum (s := high) (fun x hx => (high_bounds x hx).1)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] at b
    change _ + hQ ≤ _ at b
    have sub := sum_le_sum_of_subset_of_nonneg highSub
      (f := fun x => (rowRank A x 2).card) (fun _ _ _ => Nat.zero_le _)
    have total : ∑ x ∈ F, (rowRank A x 2).card ≤ 8 := by
      rw [rowRank_sum lin hF]
      exact (atRank_le subAQ 2).trans p8
    omega
  have ht_bound : hT + 2 * hQ ≤ 3 * high.card := by
    have b := sum_le_sum (s := high) (fun x hx => (high_bounds x hx).2)
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id] at b
    change hT + 2 * hQ ≤ high.card * 3 at b
    omega
  have free_quad : nQ ≤ hQ + 2 * (5 - high.card) := by
    have dis : Disjoint high (F \ high) :=
      disjoint_left.mpr (fun x h₁ h₂ => (mem_sdiff.mp h₂).2 h₁)
    have union : high ∪ (F \ high) = F := by
      ext x
      simp only [mem_union,mem_sdiff]
      have hx : x ∈ high → x ∈ F := fun h => highSub h
      tauto
    have eq := sum_union dis (f := fun x => (rowRank A x 4).card)
    rw [union, rowRank_sum lin hF] at eq
    have bd : ∑ x ∈ F \ high, (rowRank A x 4).card ≤ ∑ _x ∈ F \ high, 2 := by
      apply sum_le_sum
      intro x hx
      have b := (ar x (mem_sdiff.mp hx).1).2
      omega
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_sdiff_of_subset highSub,cF] at bd
    change nQ = hQ + _ at eq
    omega
  have hcard : high.card ≤ 5 := (card_le_card highSub).trans cF.le
  have max_row (x : Fin 13) (hx : x ∈ F) : (star A x).card ≤ 8 := by
    obtain ⟨a,b⟩ := ar x hx
    omega
  let S := atRank A 4 ∪ high.biUnion (fun x => rowRank A x 3)
  have s_bound : S.card ≤ nQ + hT := (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
  have few : S.card ≤ 13 := by omega
  have miss (big : S.card = 13) : ∃ L ∈ S, ∃ M ∈ S, L ≠ M ∧ Disjoint L M := by
    have three : high.card = 3 := by omega
    have nine : hT = 9 := by omega
    have all (x : Fin 13) (hx : x ∈ high) : (rowRank A x 3).card = 3 := by
      have eq := sum_erase_add high (fun a => (rowRank A a 3).card) hx
      have b : ∑ a ∈ high.erase x, (rowRank A a 3).card ≤ ∑ _a ∈ high.erase x, 3 := by
        apply sum_le_sum
        intro a ha
        have this := (high_bounds a (mem_erase.mp ha).2).2
        omega
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem hx,three] at b
      have c := (high_bounds x hx).2
      change _ + _ = hT at eq
      omega
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < high.card by omega)
    obtain ⟨L,hL⟩ := card_pos.mp (show 0 < (rowRank A x 3).card by rw [all x hx]; decide)
    obtain ⟨M,hM,hn,dis⟩ := two_anchor_triples_apart g hF (highSub hx) (highSub hy) ne hL (by rw [all y hy])
    exact ⟨L,mem_union_right _ (mem_biUnion.mpr ⟨x,hx,hL⟩),
      M,mem_union_right _ (mem_biUnion.mpr ⟨y,hy,hM⟩),hn,dis⟩
  have colorA : EFLCritical.Colorable A 12 := by
    apply colour_of_almost_clique few miss
    intro L hL deg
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
  have core_col : EFLCritical.Colorable (A ∪ R) 13 := reserve_from_color reserve rem colorA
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

/-- The m=24 profile p=8, t=10, q=5, f=1. -/
theorem m24_p8_t10_q5_f1_colorable (size : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : Linear Q) (cover : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (p8 : count Q 2 = 8) (t10 : count Q 3 = 10) (q5 : count Q 4 = 5) (f1 : count Q 5 = 1) :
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
  refine five_quads_anchor_colorable size lin cover hQ cF rk ?_ p8.le q5
  rw [sum_rank rk (fun k => k - 1),rem 2 (by decide),rem 3 (by decide),rem 4 (by decide)]
  omega

#check @m24_p8_t10_q5_f1_colorable
end EFL13M24FiveQuads
