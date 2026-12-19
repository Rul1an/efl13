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

private theorem outside_weight (h : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (cF : F.card = 5)
    (budget : ∑ L ∈ Q.erase F, (L.card - 1) = 42) :
    ∑ L ∈ exterior Q F, (L.card - 1) = 2 := by
  have inward := anchored_sum h.linear hF (fun L => L.card - 1)
  have w : (∑ x ∈ F, ∑ L ∈ star (anchored Q F) x, (L.card - 1)) = 40 := by
    rw [sum_congr rfl (fun x hx => by
      rw [row_star_eq x hx, anchor_weight h hF cF hx]),sum_const,cF]
    rfl
  have part : anchored Q F ∪ exterior Q F = Q.erase F := by
    ext L
    simp only [anchored, exterior, mem_union, mem_filter]
    tauto
  have dis : Disjoint (anchored Q F) (exterior Q F) := by
    rw [disjoint_left]
    exact fun L hL hM => (mem_filter.mp hL).2 (mem_filter.mp hM).2
  have e := sum_union dis (f := fun L : Line => L.card - 1)
  rw [part,budget,← inward,w] at e
  omega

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

private theorem outside_options (size : ∀ L ∈ Q, 2 ≤ L.card)
    (w : ∑ L ∈ exterior Q F, (L.card - 1) = 2) :
    (∃ P ∈ exterior Q F, P.card = 3 ∧ exterior Q F = {P}) ∨
    (∃ P ∈ exterior Q F, ∃ B ∈ exterior Q F,
      P ≠ B ∧ P.card = 2 ∧ B.card = 2 ∧ exterior Q F = {P,B}) := by
  let E := exterior Q F
  have lo (L : Line) (hL : L ∈ E) : 1 ≤ L.card - 1 := by
    have := size L (mem_erase.mp (mem_filter.mp hL).1).2
    omega
  have c := sum_le_sum lo
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,w] at c
  have pos : 0 < E.card := by
    by_contra hn
    have empty : E = ∅ := card_eq_zero.mp (by omega)
    simp [E, empty] at w
  have cases : E.card = 1 ∨ E.card = 2 := by omega
  rcases cases with c1 | c2
  · obtain ⟨P,e⟩ := card_eq_one.mp c1
    have mem : P ∈ E := e ▸ mem_singleton_self P
    change (∑ L ∈ E, (L.card - 1)) = 2 at w
    rw [e,sum_singleton] at w
    exact Or.inl ⟨P,mem,by omega,e⟩
  · obtain ⟨P,B,ne,e⟩ := card_eq_two.mp c2
    have hp : P ∈ E := e ▸ mem_insert_self _ _
    have hb : B ∈ E := e ▸ mem_insert_of_mem (mem_singleton_self _)
    have lp := lo P hp
    have lb := lo B hb
    change (∑ L ∈ E, (L.card - 1)) = 2 at w
    rw [e,sum_insert (by simpa using ne),sum_singleton] at w
    exact Or.inr ⟨P,hp,B,hb,ne,by omega,by omega,e⟩

private theorem no_extras (E : Family) (partition : A ∪ E = Q.erase F)
    {P : Line} (pE : P ∈ E) (apart : Disjoint A E) :
    Q \ ({F,P} : Family) = A ∪ E.erase P := by
  ext L
  have p : L ∈ A ∪ E ↔ L ∈ A ∨ L ∈ E := mem_union
  rw [partition,mem_erase] at p
  have dis (lA : L ∈ A) : L ≠ P := fun e => disjoint_left.mp apart (e ▸ lA) pE
  simp only [mem_sdiff,mem_insert,mem_singleton,mem_union,mem_erase]
  constructor
  · rintro ⟨lQ,n⟩
    have ⟨nf,np⟩ := not_or.mp n
    exact (p.mp ⟨nf,lQ⟩).imp id (fun e => ⟨np,e⟩)
  · rintro (la | ⟨np,le⟩)
    · obtain ⟨nf,lQ⟩ := p.mpr (Or.inl la)
      exact ⟨lQ,not_or.mpr ⟨nf,dis la⟩⟩
    · obtain ⟨nf,lQ⟩ := p.mpr (Or.inr le)
      exact ⟨lQ,not_or.mpr ⟨nf,np⟩⟩

private theorem extra_bound {D : Family} {L : Line} :
    (EFLCritical.neighbors (A ∪ D) L \ A).card ≤
      (D.filter (fun N => (L ∩ N).Nonempty)).card := by
  apply card_le_card
  intro N hN
  obtain ⟨hN,na⟩ := mem_sdiff.mp hN
  obtain ⟨hN,meet⟩ := mem_filter.mp hN
  have hD := (mem_union.mp (mem_erase.mp hN).2).resolve_left na
  exact mem_filter.mpr ⟨hD,meet⟩

private theorem atRank_le (sub : A ⊆ Q) (k : Nat) : (atRank A k).card ≤ count Q k := by
  apply card_le_card
  intro L hL
  obtain ⟨ma,ca⟩ := mem_filter.mp hL
  exact mem_filter.mpr ⟨sub ma,ca⟩

private theorem hit_pair_bound (h : EFLLeeg15.Lineair Q) (sub : A ⊆ Q)
    {B : Line} (cB : B.card = 2) {x : Fin 13} (hx : x ∉ B) :
    ((rowRank A x 3).filter (fun L => (L ∩ B).Nonempty)).card ≤ 2 := by
  let S := (rowRank A x 3).filter (fun L => (L ∩ B).Nonempty)
  have witness : ∀ L ∈ S, ∃ z, z ∈ B ∧ z ∈ L := by
    intro L hL
    obtain ⟨z,hz⟩ := (mem_filter.mp hL).2
    exact ⟨z,(mem_inter.mp hz).2,(mem_inter.mp hz).1⟩
  choose! pick hp using witness
  have b : S.card ≤ B.card := by
    apply card_le_card_of_injOn pick
    · exact fun L hL => (hp L hL).1
    · intro L hL M hM eq
      obtain ⟨a,xL⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hL).1).1
      obtain ⟨b,xM⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hM).1).1
      exact EFLLeeg15.uniekL h (sub a) (sub b) (x := pick L) (y := x)
        (fun e => hx (e ▸ (hp L hL).1)) (hp L hL).2 xL (eq ▸ (hp M hM).2) xM
  rwa [cB] at b

private theorem convert (col : EFLCritical.Colorable Q 13) : EFL13Completion.Colorable Q := by
  obtain ⟨c,bound,proper⟩ := col
  refine ⟨fun L => ⟨c L.val,bound _ L.property⟩, ?_⟩
  intro L M ne meet eq
  obtain ⟨x,hx,hy⟩ := meet
  exact proper _ L.property _ M.property (fun e => ne (Subtype.ext e))
    ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩ (congrArg Fin.val eq)
/-- Exact profile m=21 with two pairs, fourteen triples, four quads and one five. -/
theorem m21_p2_t14_q4_f1_colorable (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cover : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (p2 : count Q 2 = 2) (t14 : count Q 3 = 14) (q4 : count Q 4 = 4) (f1 : count Q 5 = 1) :
    EFL13Completion.Colorable Q := by
  let h : EFLLeeg15.Lineair Q := ⟨size,lin,cover⟩
  obtain ⟨F,hF⟩ := card_eq_one.mp f1
  obtain ⟨hFQ,cF⟩ := mem_filter.mp (hF ▸ mem_singleton_self F)
  let A := anchored Q F
  let E := exterior Q F
  have subA : A ⊆ Q.erase F := filter_subset _ _
  have subAQ : A ⊆ Q := subA.trans (erase_subset _ _)
  have subE : E ⊆ Q.erase F := filter_subset _ _
  have apart : Disjoint A E := by
    rw [disjoint_left]
    exact fun L hL hM => (mem_filter.mp hL).2 (mem_filter.mp hM).2
  have part : A ∪ E = Q.erase F := by
    ext L
    simp only [A,E,anchored, exterior, mem_union, mem_filter]
    tauto
  have hit (L : Line) (hL : L ∈ A) : ¬ Disjoint L F := (mem_filter.mp hL).2
  have rk (L : Line) (hL : L ∈ Q.erase F) : 2 ≤ L.card ∧ L.card ≤ 4 := by
    obtain ⟨ne,hQ⟩ := mem_erase.mp hL
    refine ⟨size L hQ, ?_⟩
    have := cap L hQ
    by_contra hn
    have mm : L ∈ Q.filter (fun L => L.card = 5) := mem_filter.mpr ⟨hQ,by omega⟩
    rw [hF,mem_singleton] at mm
    exact ne mm
  have rem (k : Nat) (ne : k ≠ 5) : (atRank (Q.erase F) k).card = count Q k := by
    change _ = (Q.filter (fun L => L.card = k)).card
    congr 1
    ext L
    by_cases eq : L = F
    · subst L
      simp [atRank,cF,Ne.symm ne]
    · simp [atRank,eq]
  have budget : ∑ L ∈ Q.erase F, (L.card - 1) = 42 := by
    rw [sum_rank rk (fun k => k - 1),rem 2 (by decide),rem 3 (by decide),rem 4 (by decide),p2,t14,q4]
  have opts := outside_options size (outside_weight h hFQ cF budget)
  have ar (x : Fin 13) (hx : x ∈ F) :
      (star A x).card = (rowRank A x 2).card + (rowRank A x 3).card + (rowRank A x 4).card ∧
      (rowRank A x 2).card + 2*(rowRank A x 3).card + 3*(rowRank A x 4).card = 8 :=
    row_arithmetic h hFQ cF rk hx
  have tp : ∑ x ∈ F, (rowRank A x 2).card ≤ 2 := by
    rw [rowRank_sum lin hFQ]
    exact (atRank_le subAQ 2).trans (Nat.le_of_eq p2)
  have tt : ∑ x ∈ F, (rowRank A x 3).card ≤ 14 := by
    rw [rowRank_sum lin hFQ]
    exact (atRank_le subAQ 3).trans (Nat.le_of_eq t14)
  have quad : (atRank A 4).card ≤ 4 := (atRank_le subAQ 4).trans (Nat.le_of_eq q4)
  have reserve_apart {P : Line} (pE : P ∈ E) :
      ∀ L ∈ ({F,P} : Family), ∀ M ∈ ({F,P} : Family), L ≠ M → Disjoint L M := by
    intro L hL M hM ne
    have dis := (mem_filter.mp pE).2
    simp only [mem_insert,mem_singleton] at hL hM
    rcases hL with rfl | rfl <;> rcases hM with rfl | rfl
    · exact (ne rfl).elim
    · exact dis.symm
    · exact dis
    · exact (ne rfl).elim
  apply convert
  rcases opts with ⟨P,hP,_,out⟩ | ⟨P,hP,B,hB,ne,cP,cB,out⟩
  · have H_eq : Q \ ({F,P} : Family) = A := by
      rw [no_extras E part hP apart,show E = {P} from out]
      simp
    let high := F.filter (fun x => 5 ≤ (star A x).card)
    have pmax (x : Fin 13) : (rowRank A x 2).card ≤ 2 :=
      (atRank_le (show star A x ⊆ Q from (filter_subset _ _).trans subAQ) 2).trans
        (Nat.le_of_eq p2)
    have max_row (x : Fin 13) (hx : x ∈ F) : (star A x).card ≤ 5 := by
      obtain ⟨a,b⟩ := ar x hx
      have := pmax x
      omega
    have pair_high (x : Fin 13) (hx : x ∈ high) : 2 ≤ (rowRank A x 2).card := by
      obtain ⟨hxF,hx5⟩ := mem_filter.mp hx
      obtain ⟨a,b⟩ := ar x hxF
      omega
    have high_one : high.card ≤ 1 := by
      have lo := sum_le_sum pair_high
      rw [sum_const,nsmul_eq_mul,Nat.cast_id] at lo
      have hi := sum_le_sum_of_subset_of_nonneg (filter_subset (fun x => 5 ≤ (star A x).card) F)
        (f := fun x => (rowRank A x 2).card) (fun _ _ _ => Nat.zero_le _)
      change (∑ x ∈ high, (rowRank A x 2).card) ≤ _ at hi
      omega
    have fewT : (high.biUnion (fun x => rowRank A x 3)).card ≤ 3 := by
      have three (x : Fin 13) (hx : x ∈ high) : (rowRank A x 3).card ≤ 3 := by
        obtain ⟨hxF,_⟩ := mem_filter.mp hx
        have b := (ar x hxF).2
        have := pair_high x hx
        omega
      have b := card_biUnion_le.trans (sum_le_sum three)
      rw [sum_const,nsmul_eq_mul,Nat.cast_id] at b
      omega
    let S := atRank A 4 ∪ high.biUnion (fun x => rowRank A x 3)
    have few : S.card ≤ 12 := by
      exact (card_union_le _ _).trans ((Nat.add_le_add quad fewT).trans (by decide))
    apply EFLReservePeel.reserve_colour (k := 12) (reserve_apart hP) few
    intro L hL deg
    rw [H_eq] at hL deg
    obtain ⟨lo,hi⟩ := rk L (subA hL)
    by_cases c4 : L.card = 4
    · exact mem_union_left _ (mem_filter.mpr ⟨hL,c4⟩)
    obtain ⟨x,hxL,hxF⟩ := not_disjoint_iff.mp (hit L hL)
    have d := EFLReserveRows.anchored_neighbors (H := A) h hFQ cF subA hit hL hxF hxL
    have no : (EFLCritical.neighbors A L \ A) = ∅ := by
      apply sdiff_eq_empty_iff_subset.mpr
      exact fun M hM => (mem_erase.mp (mem_filter.mp hM).1).2
    rw [no,card_empty,add_zero] at d
    change (EFLCritical.neighbors A L).card ≤ (star A x).card - 1 + 4*(L.card-1) at d
    have mx := max_row x hxF
    have c3 : L.card = 3 := by omega
    have hh : x ∈ high := mem_filter.mpr ⟨hxF,by omega⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,hh,mem_filter.mpr ⟨mem_filter.mpr ⟨hL,hxL⟩,c3⟩⟩)
  · have H_eq : Q \ ({F,P} : Family) = A ∪ {B} := by
      rw [no_extras E part hP apart,show E = {P,B} from out]
      simp [ne]
    have noPairs : atRank A 2 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro L hL
      obtain ⟨hLA,cL⟩ := mem_filter.mp hL
      have bP : P ∈ atRank Q 2 := mem_filter.mpr ⟨(mem_erase.mp (subE hP)).2,cP⟩
      have bB : B ∈ atRank Q 2 := mem_filter.mpr ⟨(mem_erase.mp (subE hB)).2,cB⟩
      have nP : L ≠ P := fun e => disjoint_left.mp apart (e ▸ hLA) hP
      have nB : L ≠ B := fun e => disjoint_left.mp apart (e ▸ hLA) hB
      have inc : (insert L ({P,B} : Family)) ⊆ atRank Q 2 :=
        insert_subset (mem_filter.mpr ⟨subAQ hLA,cL⟩)
          (insert_subset bP (singleton_subset_iff.mpr bB))
      have c := card_le_card inc
      rw [card_insert_of_notMem (by simp [nP,nB]),card_pair ne] at c
      change 3 ≤ count Q 2 at c
      omega
    have row_p0 (x : Fin 13) : (rowRank A x 2).card = 0 := by
      have inc : rowRank A x 2 ⊆ atRank A 2 := fun L hL =>
        mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hL).1).1,(mem_filter.mp hL).2⟩
      have b := card_le_card inc
      rw [noPairs,card_empty] at b
      omega
    let high := F.filter (fun x => 4 ≤ (star A x).card)
    have max_row (x : Fin 13) (hx : x ∈ F) : (star A x).card ≤ 4 := by
      obtain ⟨a,b⟩ := ar x hx
      rw [row_p0 x] at a b
      omega
    have high_triples (x : Fin 13) (hx : x ∈ high) : 4 ≤ (rowRank A x 3).card := by
      obtain ⟨hxF,hx4⟩ := mem_filter.mp hx
      obtain ⟨a,b⟩ := ar x hxF
      rw [row_p0 x] at a b
      omega
    have high3 : high.card ≤ 3 := by
      have lo := sum_le_sum high_triples
      rw [sum_const,nsmul_eq_mul,Nat.cast_id] at lo
      have hi := sum_le_sum_of_subset_of_nonneg (filter_subset (fun x => 4 ≤ (star A x).card) F)
        (f := fun x => (rowRank A x 3).card) (fun _ _ _ => Nat.zero_le _)
      change (∑ x ∈ high, (rowRank A x 3).card) ≤ _ at hi
      omega
    let candidates (x : Fin 13) := (rowRank A x 3).filter (fun L => (L ∩ B).Nonempty)
    have fewT : (high.biUnion candidates).card ≤ 6 := by
      have bnd (x : Fin 13) (hx : x ∈ high) : (candidates x).card ≤ 2 :=
        hit_pair_bound h subAQ cB
          (fun hxB => disjoint_left.mp (mem_filter.mp hB).2 hxB (mem_filter.mp hx).1)
      have b := card_biUnion_le.trans (sum_le_sum bnd)
      rw [sum_const,nsmul_eq_mul,Nat.cast_id] at b
      omega
    let S := insert B (atRank A 4) ∪ high.biUnion candidates
    have few : S.card ≤ 12 := by
      have quads := (card_insert_le B (atRank A 4)).trans (Nat.add_le_add_right quad 1)
      exact (card_union_le _ _).trans ((Nat.add_le_add quads fewT).trans (by decide))
    apply EFLReservePeel.reserve_colour (k := 12) (reserve_apart hP) few
    intro L hL deg
    rw [H_eq] at hL deg
    rcases mem_union.mp hL with hL | hL
    · by_cases c4 : L.card = 4
      · exact mem_union_left _ (mem_insert_of_mem (mem_filter.mpr ⟨hL,c4⟩))
      obtain ⟨lo,hi⟩ := rk L (subA hL)
      have n2 : L.card ≠ 2 := by
        intro c2
        have m : L ∈ atRank A 2 := mem_filter.mpr ⟨hL,c2⟩
        rw [noPairs] at m
        exact notMem_empty _ m
      have c3 : L.card = 3 := by omega
      obtain ⟨x,hxL,hxF⟩ := not_disjoint_iff.mp (hit L hL)
      have d := EFLReserveRows.anchored_neighbors (H := A ∪ {B}) h hFQ cF subA hit hL hxF hxL
      change (EFLCritical.neighbors (A ∪ {B}) L).card ≤
        (star A x).card - 1 + 4*(L.card-1) + (EFLCritical.neighbors (A ∪ {B}) L \ A).card at d
      have e : (EFLCritical.neighbors (A ∪ {B}) L \ A).card ≤
          (({B} : Family).filter (fun N => (L ∩ N).Nonempty)).card := extra_bound
      have e1 := e.trans (card_le_card (filter_subset _ ({B} : Family)))
      rw [card_singleton] at e1
      have max := max_row x hxF
      have hh : x ∈ high := mem_filter.mpr ⟨hxF,by omega⟩
      have meet : (L ∩ B).Nonempty := by
        by_contra n
        have empty : (({B} : Family).filter (fun N => (L ∩ N).Nonempty)) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro N hN
          obtain ⟨he,meet⟩ := mem_filter.mp hN
          rw [mem_singleton.mp he] at meet
          exact n meet
        rw [empty,card_empty] at e
        omega
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨x,hh,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hL,hxL⟩,c3⟩,meet⟩⟩)
    · rw [mem_singleton] at hL
      subst L
      exact mem_union_left _ (mem_insert_self _ _)


end EFL13Geometry
