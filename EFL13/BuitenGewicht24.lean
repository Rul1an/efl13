module
public import EFL13.ReservePeel
public import EFL13.AnkerBuren
@[expose] public section

namespace EFL13Geometry
open Finset
variable {Q A : Family} {F : Line}

def m24_star (A : Family) (x : Fin 13) : Family := A.filter (fun L => x ∈ L)

private theorem anchor_weight (h : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (cF : F.card = 5)
    {x : Fin 13} (hx : x ∈ F) : ∑ L ∈ m24_star (Q.erase F) x, (L.card - 1) = 8 := by
  have fmem : F ∈ m24_star Q x := mem_filter.mpr ⟨hF,hx⟩
  have eq : (m24_star Q x).erase F = m24_star (Q.erase F) x := by
    ext L
    simp [m24_star, and_assoc]
  have hw := EFLLeeg15.graadL h x
  change (∑ L ∈ m24_star Q x, (L.card - 1)) = 12 at hw
  have e := sum_erase_add (m24_star Q x) (fun L : Line => L.card - 1) fmem
  rw [eq, hw, cF] at e
  omega

def m24_atRank (A : Family) (k : Nat) : Family := A.filter (fun L => L.card = k)

def m24_rowRank (A : Family) (x : Fin 13) (k : Nat) : Family :=
  m24_atRank (m24_star A x) k

theorem m24_sum_rank {A : Family} (bounds : ∀ L ∈ A, 2 ≤ L.card ∧ L.card ≤ 4)
    (w : Nat → Nat) :
    ∑ L ∈ A, w L.card = (m24_atRank A 2).card * w 2 +
      (m24_atRank A 3).card * w 3 + (m24_atRank A 4).card * w 4 := by
  have one (L : Line) (hL : L ∈ A) :
      w L.card = (if L.card = 2 then w 2 else 0) +
        (if L.card = 3 then w 3 else 0) + (if L.card = 4 then w 4 else 0) := by
    obtain ⟨hl,hu⟩ := bounds L hL
    interval_cases L.card <;> simp
  rw [sum_congr rfl one, sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter,
    ← sum_filter, sum_const, sum_const, sum_const]
  simp [m24_atRank, nsmul_eq_mul]

def m24_exterior (Q : Family) (F : Line) := (Q.erase F).filter (fun L => Disjoint L F)
def m24_anchored (Q : Family) (F : Line) := (Q.erase F).filter (fun L => ¬ Disjoint L F)

private theorem row_star_eq (x : Fin 13) (hx : x ∈ F) :
    m24_star (m24_anchored Q F) x = m24_star (Q.erase F) x := by
  ext L
  simp only [m24_star, m24_anchored, mem_filter]
  exact ⟨fun ⟨⟨h,_⟩,hxL⟩ => ⟨h,hxL⟩,
    fun ⟨h,hxL⟩ => ⟨⟨h,fun dis => disjoint_left.mp dis hxL hx⟩,hxL⟩⟩

private theorem anchored_sum (lin : Linear Q) (hF : F ∈ Q) (w : Line → Nat) :
    (∑ x ∈ F, ∑ L ∈ m24_star (m24_anchored Q F) x, w L) = ∑ L ∈ m24_anchored Q F, w L := by
  have swap : (∑ x ∈ F, ∑ L ∈ m24_star (m24_anchored Q F) x, w L) =
      ∑ L ∈ m24_anchored Q F, (F ∩ L).card * w L := by
    simp only [m24_star,sum_filter]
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
    (∑ x ∈ F, (m24_rowRank (m24_anchored Q F) x k).card) = (m24_atRank (m24_anchored Q F) k).card := by
  have eq (S : Family) :
      (m24_atRank S k).card = ∑ L ∈ S, (if L.card = k then 1 else 0) := by
    rw [← sum_filter]
    simp [m24_atRank]
  simp only [m24_rowRank,eq]
  exact anchored_sum lin hF _

theorem m24_row_arithmetic (h : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (cF : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4) {x : Fin 13} (hx : x ∈ F) :
    let A := m24_anchored Q F
    (m24_star A x).card = (m24_rowRank A x 2).card + (m24_rowRank A x 3).card + (m24_rowRank A x 4).card ∧
    (m24_rowRank A x 2).card + 2*(m24_rowRank A x 3).card + 3*(m24_rowRank A x 4).card = 8 := by
  let S := m24_star (m24_anchored Q F) x
  have b : ∀ L ∈ S, 2 ≤ L.card ∧ L.card ≤ 4 :=
    fun L hL => rk L (mem_filter.mp (mem_filter.mp hL).1).1
  have eq := m24_sum_rank b (fun _ => 1)
  have w := m24_sum_rank b (fun k => k - 1)
  have total : ∑ L ∈ S, (L.card - 1) = 8 := by
    rw [show S = m24_star (Q.erase F) x from row_star_eq x hx,anchor_weight h hF cF hx]
  change _ ∧ _
  constructor
  · simpa [S,m24_rowRank] using eq
  · change _ = (m24_rowRank (m24_anchored Q F) x 2).card * 1 + (m24_rowRank (m24_anchored Q F) x 3).card * 2 +
      (m24_rowRank (m24_anchored Q F) x 4).card * 3 at w
    omega

private theorem atRank_le (sub : A ⊆ Q) (k : Nat) : (m24_atRank A k).card ≤ count Q k := by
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
theorem m24_split_around (Q : Family) (F : Line) :
    m24_anchored Q F ∪ m24_exterior Q F = Q.erase F ∧ Disjoint (m24_anchored Q F) (m24_exterior Q F) := by
  constructor
  · ext L
    simp only [m24_anchored, m24_exterior, mem_union, mem_filter]
    tauto
  · rw [disjoint_left]
    exact fun L hL hM => (mem_filter.mp hL).2 (mem_filter.mp hM).2

theorem m24_outer_weight (h : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (cF : F.card = 5)
    (budget : ∑ L ∈ Q.erase F, (L.card - 1) = 44) :
    (∑ L ∈ m24_exterior Q F, (L.card - 1)) = 4 := by
  have inward := anchored_sum h.linear hF (fun L => L.card - 1)
  have w : (∑ x ∈ F, ∑ L ∈ m24_star (m24_anchored Q F) x, (L.card - 1)) = 40 := by
    rw [sum_congr rfl (fun x hx => by
      rw [row_star_eq x hx, anchor_weight h hF cF hx]),sum_const,cF]
    rfl
  have e := sum_union (m24_split_around Q F).2 (f := fun L : Line => L.card - 1)
  rw [(m24_split_around Q F).1,← inward,w] at e
  omega

private theorem anchored_colored12 (size : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : Linear Q) (cover : Covers Q) (hF : F ∈ Q) (cF : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4)
    (p5 : count Q 2 ≤ 5) (q6 : count Q 4 ≤ 6) :
    EFLCritical.Colorable (m24_anchored Q F) 12 := by
  let g : EFLLeeg15.Lineair Q := ⟨size,lin,cover⟩
  let A := m24_anchored Q F
  have subA : A ⊆ Q.erase F := filter_subset _ _
  have subAQ : A ⊆ Q := subA.trans (erase_subset _ _)
  have hit (L : Line) (hL : L ∈ A) : ¬ Disjoint L F := (mem_filter.mp hL).2
  let high := F.filter (fun x => 5 ≤ (m24_star A x).card)
  have ar (x : Fin 13) (hx : x ∈ F) :
      (m24_star A x).card = (m24_rowRank A x 2).card + (m24_rowRank A x 3).card + (m24_rowRank A x 4).card ∧
      (m24_rowRank A x 2).card + 2*(m24_rowRank A x 3).card + 3*(m24_rowRank A x 4).card = 8 :=
    m24_row_arithmetic g hF cF rk hx
  have pmax (x : Fin 13) : (m24_rowRank A x 2).card ≤ 5 :=
    (atRank_le (show m24_star A x ⊆ Q from (filter_subset _ _).trans subAQ) 2).trans p5
  have max_row (x : Fin 13) (hx : x ∈ F) : (m24_star A x).card ≤ 6 := by
    obtain ⟨a,b⟩ := ar x hx
    have := pmax x
    omega
  have pair_high (x : Fin 13) (hx : x ∈ high) : 2 ≤ (m24_rowRank A x 2).card := by
    obtain ⟨hxF,hx5⟩ := mem_filter.mp hx
    obtain ⟨a,b⟩ := ar x hxF
    omega
  have high_two : high.card ≤ 2 := by
    have lo := sum_le_sum pair_high
    rw [sum_const,nsmul_eq_mul,Nat.cast_id] at lo
    have hi := sum_le_sum_of_subset_of_nonneg (filter_subset (fun x => 5 ≤ (m24_star A x).card) F)
      (f := fun x => (m24_rowRank A x 2).card) (fun _ _ _ => Nat.zero_le _)
    change (∑ x ∈ high, (m24_rowRank A x 2).card) ≤ _ at hi
    have total : ∑ x ∈ F, (m24_rowRank A x 2).card ≤ 5 := by
      rw [rowRank_sum lin hF]
      exact (atRank_le subAQ 2).trans p5
    omega
  have fewT : (high.biUnion (fun x => m24_rowRank A x 3)).card ≤ 6 := by
    have three (x : Fin 13) (hx : x ∈ high) : (m24_rowRank A x 3).card ≤ 3 := by
      have b := (ar x (mem_filter.mp hx).1).2
      have := pair_high x hx
      omega
    have b := card_biUnion_le.trans (sum_le_sum three)
    rw [sum_const,nsmul_eq_mul,Nat.cast_id] at b
    omega
  let S := m24_atRank A 4 ∪ high.biUnion (fun x => m24_rowRank A x 3)
  have few : S.card ≤ 12 := by
    exact (card_union_le _ _).trans (Nat.add_le_add ((atRank_le subAQ 4).trans q6) fewT)
  apply EFLReservePeel.colour_of_few_high few
  intro L hL deg
  change 12 ≤ (EFLCritical.neighbors A L).card at deg
  obtain ⟨lo,hi⟩ := rk L (subA hL)
  by_cases c4 : L.card = 4
  · exact mem_union_left _ (mem_filter.mpr ⟨hL,c4⟩)
  obtain ⟨x,hxL,hxF⟩ := not_disjoint_iff.mp (hit L hL)
  have d := EFLReserveRows.anchored_neighbors (H := A) g hF cF subA hit hL hxF hxL
  have no : (EFLCritical.neighbors A L \ A) = ∅ := by
    apply sdiff_eq_empty_iff_subset.mpr
    exact fun M hM => (mem_erase.mp (mem_filter.mp hM).1).2
  rw [no,card_empty,add_zero] at d
  change (EFLCritical.neighbors A L).card ≤ (m24_star A x).card - 1 + 4*(L.card-1) at d
  have mx := max_row x hxF
  have c3 : L.card = 3 := by omega
  have hh : x ∈ high := mem_filter.mpr ⟨hxF,by omega⟩
  exact mem_union_right _ (mem_biUnion.mpr ⟨x,hh,mem_filter.mpr ⟨mem_filter.mpr ⟨hL,hxL⟩,c3⟩⟩)

theorem m24_outside_card {x : Fin 13} (h : EFLLeeg15.Lineair Q) (hF : F ∈ Q)
    (cF : F.card = 5) (hx : x ∉ F) : (m24_star (m24_anchored Q F) x).card = 5 := by
  let A := m24_anchored Q F
  have hit (L : Line) (hL : L ∈ A) : ¬ Disjoint L F := (mem_filter.mp hL).2
  have subA : A ⊆ Q := (filter_subset _ _).trans (erase_subset _ _)
  have hi := EFLReserveRows.row_outside h subA hit hx
  change (m24_star A x).card ≤ F.card at hi
  have existsLine (y : Fin 13) (hy : y ∈ F) : ∃ L, L ∈ m24_star A x ∧ y ∈ L := by
    obtain ⟨L,hL,hxL,hyL⟩ := h.cover x y (fun e => hx (e ▸ hy))
    have ne : L ≠ F := fun e => hx (e ▸ hxL)
    exact ⟨L,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hL⟩,
      fun d => disjoint_left.mp d hyL hy⟩,hxL⟩,hyL⟩
  choose! pick hp using existsLine
  have lower : F.card ≤ (m24_star A x).card := by
    apply card_le_card_of_injOn pick
    · exact fun y hy => (hp y hy).1
    · intro y hy z hz eq
      by_contra ne
      have hY := (mem_filter.mp (hp y hy).1).1
      have e := EFLLeeg15.uniekL h (subA hY) hF ne (hp y hy).2 (eq ▸ (hp z hz).2) hy hz
      exact hx (e ▸ (mem_filter.mp (hp y hy).1).2)
  change (m24_star A x).card = 5
  omega

private theorem pair_of_point {L : Line} (cL : L.card = 2) {x : Fin 13} (hx : x ∈ L) :
    ∃ y, y ≠ x ∧ L = {x,y} := by
  have one : (L.erase x).card = 1 := by rw [card_erase_of_mem hx,cL]
  obtain ⟨y,e⟩ := card_eq_one.mp one
  have hm : y ∈ L.erase x := e ▸ mem_singleton_self y
  refine ⟨y,(mem_erase.mp hm).1,?_⟩
  have a := insert_erase hx
  rw [e] at a
  exact a.symm

private theorem disjoint_pair_or_star {E : Family} (cE : E.card = 4)
    (pair : ∀ L ∈ E, L.card = 2) :
    (∃ L ∈ E, ∃ M ∈ E, Disjoint L M) ∨ ∃ x : Fin 13, ∀ L ∈ E, x ∈ L := by
  by_cases yes : ∃ L ∈ E, ∃ M ∈ E, Disjoint L M
  · exact Or.inl yes
  apply Or.inr
  by_contra no
  push Not at no
  have meet (L : Line) (hL : L ∈ E) (M : Line) (hM : M ∈ E) :
      ∃ x ∈ L, x ∈ M := not_disjoint_iff.mp (fun h => yes ⟨L,hL,M,hM,h⟩)
  obtain ⟨A,hA⟩ := card_pos.mp (show 0 < E.card by rw [cE]; decide)
  obtain ⟨x,y,nxy,rfl⟩ := card_eq_two.mp (pair A hA)
  obtain ⟨B,hB,xB⟩ := no x
  obtain ⟨a,ha,haB⟩ := meet {x,y} hA B hB
  have yB : y ∈ B := by
    rcases mem_insert.mp ha with rfl | ha
    · exact (xB haB).elim
    · rwa [mem_singleton.mp ha] at haB
  obtain ⟨z,nzy,rfl⟩ := pair_of_point (pair B hB) yB
  have nzx : z ≠ x := fun e => xB (e ▸ (by simp : z ∈ ({y,z} : Line)))
  obtain ⟨C,hC,yC⟩ := no y
  obtain ⟨a,ha,haC⟩ := meet {x,y} hA C hC
  have xC : x ∈ C := by
    rcases mem_insert.mp ha with rfl | ha
    · exact haC
    · exact (yC (mem_singleton.mp ha ▸ haC)).elim
  obtain ⟨b,hb,hbC⟩ := meet {y,z} hB C hC
  have zC : z ∈ C := by
    rcases mem_insert.mp hb with rfl | hb
    · exact (yC hbC).elim
    · rwa [mem_singleton.mp hb] at hbC
  have eC : C = {x,z} := EFLLeeg15.eq_pair_of_card (pair C hC) nzx.symm xC zC
  subst C
  have sub : E ⊆ ({x,y,z} : Line).powersetCard 2 := by
    intro L hL
    apply mem_powersetCard.mpr
    refine ⟨?_,pair L hL⟩
    intro u hu
    by_contra out
    obtain ⟨v,_,rfl⟩ := pair_of_point (pair L hL) hu
    have common (M : Line) (hm : M ∈ E) (sm : M ⊆ ({x,y,z} : Line)) : v ∈ M := by
      obtain ⟨z,hz,hzM⟩ := meet {u,v} hL M hm
      rcases mem_insert.mp hz with rfl | he
      · exact (out (sm hzM)).elim
      · rwa [mem_singleton.mp he] at hzM
    have a := common {x,y} hA (by simp)
    have b := common {y,z} hB (by simp)
    have c := common {x,z} hC (by simp)
    simp only [mem_insert,mem_singleton] at a b c
    rcases a with rfl | rfl
    · exact b.elim nxy nzx.symm
    · exact c.elim nxy.symm nzy.symm
  have b := card_le_card sub
  have three : ({x,y,z} : Line).card = 3 := by
    rw [card_insert_of_notMem (by simp [nxy,nzx.symm]),card_pair nzy.symm]
  rw [cE,card_powersetCard,three] at b
  contradiction

private theorem m24_no_pair_star (h : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (cF : F.card = 5)
    (p5 : count Q 2 ≤ 5) (cE : (m24_exterior Q F).card = 4)
    (pairs : ∀ L ∈ m24_exterior Q F, L.card = 2) :
    ¬ ∃ x : Fin 13, ∀ L ∈ m24_exterior Q F, x ∈ L := by
  let E := m24_exterior Q F
  change E.card = 4 at cE
  let A := m24_anchored Q F
  have dis := (m24_split_around Q F).2
  have pairBound : (m24_atRank A 2).card ≤ 1 := by
    have sub : m24_atRank A 2 ∪ E ⊆ Q.filter (fun L => L.card = 2) := by
      intro L hL
      rcases mem_union.mp hL with ha | he
      · obtain ⟨hA,h2⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp hA).1).2,h2⟩
      · exact mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp he).1).2,pairs L he⟩
    have b := card_le_card sub
    have d : Disjoint (m24_atRank A 2) E := dis.mono_left (filter_subset _ _)
    rw [card_union_of_disjoint d] at b
    change (m24_atRank A 2).card + E.card ≤ count Q 2 at b
    omega
  rintro ⟨x, common⟩
  obtain ⟨L,hL⟩ := card_pos.mp (show 0 < E.card by rw [cE]; decide)
  have hx : x ∉ F := fun hxF => disjoint_left.mp (mem_filter.mp hL).2 (common L hL) hxF
  have split : m24_star A x ∪ E = m24_star Q x := by
    ext L
    simp only [m24_star,mem_filter,mem_union]
    have p : L ∈ A ∪ E ↔ L ∈ Q.erase F := by rw [show A ∪ E = Q.erase F from (m24_split_around Q F).1]
    constructor
    · rintro (⟨a,hxL⟩ | b)
      · exact ⟨(mem_erase.mp (p.mp (mem_union_left _ a))).2,hxL⟩
      · exact ⟨(mem_erase.mp (p.mp (mem_union_right _ b))).2,common L b⟩
    · rintro ⟨hQ,hxL⟩
      have ne : L ≠ F := fun e => hx (e ▸ hxL)
      exact (mem_union.mp (p.mpr (mem_erase.mpr ⟨ne,hQ⟩))).imp (fun a => ⟨a,hxL⟩) id
  have point := EFLLeeg15.graadL h x
  change (∑ L ∈ m24_star Q x, (L.card - 1)) = 12 at point
  have e := sum_union (dis.mono_left (filter_subset _ _) : Disjoint (m24_star A x) E)
    (f := fun L : Line => L.card - 1)
  have outer : (∑ L ∈ E, (L.card - 1)) = 4 := by
    rw [sum_congr rfl (fun L hL => by rw [pairs L hL]),sum_const,cE]
    rfl
  rw [split,point,outer] at e
  have lo : ∑ _L ∈ m24_star A x, 2 ≤
      ∑ L ∈ m24_star A x, ((L.card - 1) + if L.card = 2 then 1 else 0) := by
    apply sum_le_sum
    intro L hL
    have h2 := h.size L (mem_erase.mp (mem_filter.mp (mem_filter.mp hL).1).1).2
    split <;> omega
  have star5 : (m24_star A x).card = 5 := m24_outside_card h hF cF hx
  have ps : (m24_atRank (m24_star A x) 2).card ≤ (m24_atRank A 2).card :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  rw [sum_const,star5,sum_add_distrib,← sum_filter,sum_const] at lo
  simp only [nsmul_eq_mul,Nat.cast_id,mul_one] at lo
  change 10 ≤ _ + (m24_atRank (m24_star A x) 2).card at lo
  omega

private theorem twelve_with_reserved_outside (size : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : Linear Q) (cover : Covers Q) (hF : F ∈ Q) (cF : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4)
    (p5 : count Q 2 ≤ 5) (q6 : count Q 4 ≤ 6)
    {R : Family} (rE : R ⊆ m24_exterior Q F)
    (dis : ∀ L ∈ R, ∀ M ∈ R, L ≠ M → Disjoint L M)
    (few : ((m24_exterior Q F) \ R).card ≤ 2)
    (pair : ∀ L ∈ (m24_exterior Q F) \ R, L.card = 2) : EFL13Completion.Colorable Q := by
  let A := m24_anchored Q F
  let E := m24_exterior Q F
  let H := Q \ insert F R
  let D := E \ R
  let g : EFLLeeg15.Lineair Q := ⟨size,lin,cover⟩
  have subA : A ⊆ Q := (filter_subset _ _).trans (erase_subset _ _)
  have hit (L : Line) (hL : L ∈ A) : ¬ Disjoint L F := (mem_filter.mp hL).2
  have apart : ∀ L ∈ insert F R, ∀ M ∈ insert F R, L ≠ M → Disjoint L M := by
    intro L hL M hM ne
    rcases mem_insert.mp hL with rfl | l
    · rcases mem_insert.mp hM with rfl | m
      · exact (ne rfl).elim
      · exact (mem_filter.mp (rE m)).2.symm
    · rcases mem_insert.mp hM with rfl | m
      · exact (mem_filter.mp (rE l)).2
      · exact dis L l M m ne
  have rem : H = A ∪ D := by
    ext L
    have d : L ∈ A ∪ E ↔ L ∈ Q.erase F := by
      rw [show A ∪ E = Q.erase F from (m24_split_around Q F).1]
    constructor
    · intro h
      obtain ⟨q,n⟩ := mem_sdiff.mp h
      have nf : L ≠ F := fun e => n (e ▸ mem_insert_self _ _)
      rcases mem_union.mp (d.mpr (mem_erase.mpr ⟨nf,q⟩)) with a | b
      · exact mem_union_left _ a
      · exact mem_union_right _ (mem_sdiff.mpr ⟨b,fun h => n (mem_insert_of_mem h)⟩)
    · intro h
      rcases mem_union.mp h with a | b
      · refine mem_sdiff.mpr ⟨subA a,?_⟩
        intro e
        rcases mem_insert.mp e with rfl | hr
        · exact notMem_erase _ _ (mem_filter.mp a).1
        · exact disjoint_left.mp (m24_split_around Q F).2 a (rE hr)
      · obtain ⟨he,hr⟩ := mem_sdiff.mp b
        obtain ⟨nf,q⟩ := mem_erase.mp (mem_filter.mp he).1
        exact mem_sdiff.mpr ⟨q,fun m => (mem_insert.mp m).elim nf hr⟩
  have dsmall (L : Line) (hL : L ∈ D) : (EFLCritical.neighbors H L).card ≤ 11 := by
    have incl : EFLCritical.neighbors H L ⊆ L.biUnion (m24_star A) ∪ D.erase L := by
      intro M m
      obtain ⟨er,x,hx⟩ := mem_filter.mp m
      obtain ⟨ne,hH⟩ := mem_erase.mp er
      rw [rem] at hH
      rcases mem_union.mp hH with a | d
      · exact mem_union_left _ (mem_biUnion.mpr
          ⟨x,(mem_inter.mp hx).1,mem_filter.mpr ⟨a,(mem_inter.mp hx).2⟩⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨ne,d⟩)
    have each (x : Fin 13) (hx : x ∈ L) : (m24_star A x).card ≤ 5 := by
      have ext : x ∉ F := fun hf => disjoint_left.mp (mem_filter.mp (mem_sdiff.mp hL).1).2 hx hf
      have b := EFLReserveRows.row_outside g subA hit ext
      rwa [cF] at b
    have b := (card_le_card incl).trans (card_union_le (L.biUnion (m24_star A)) (D.erase L))
    have d := (card_biUnion_le (s := L) (t := m24_star A)).trans (sum_le_sum each)
    rw [sum_const,pair L hL] at d
    change (L.biUnion (m24_star A)).card ≤ 10 at d
    have e := card_erase_of_mem hL
    change D.card ≤ 2 at few
    omega
  have hcol : EFLCritical.Colorable H 12 := by
    by_contra bad
    obtain ⟨B,hB,badB,_,crit⟩ := EFLCritical.critical_core H bad
    have bsub : B ⊆ A := by
      intro L hL
      have incoming := hB hL
      rw [rem] at incoming
      rcases mem_union.mp incoming with a | d
      · exact a
      · have ns : EFLCritical.neighbors B L ⊆ EFLCritical.neighbors H L := by
          intro M m
          obtain ⟨he,hm⟩ := mem_filter.mp m
          obtain ⟨ne,hMB⟩ := mem_erase.mp he
          exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hB hMB⟩,hm⟩
        have b := (card_le_card ns).trans (dsmall L d)
        have c := crit L hL
        omega
    exact badB (EFLCritical.restrict bsub (anchored_colored12 size lin cover hF cF rk p5 q6))
  apply convert
  obtain ⟨col,bound,proper⟩ := hcol
  let c (L : Line) := if L ∈ insert F R then 12 else col L
  refine ⟨c,?_,?_⟩
  · intro L hl
    by_cases h : L ∈ insert F R
    · simp only [c,h,ite_true]; decide
    · have b := bound L (mem_sdiff.mpr ⟨hl,h⟩)
      simp only [c,h,ite_false]; omega
  · intro L hl M hm ne meet
    by_cases a : L ∈ insert F R <;> by_cases b : M ∈ insert F R
    · obtain ⟨x,hx⟩ := meet
      obtain ⟨xl,xm⟩ := mem_inter.mp hx
      exact False.elim (disjoint_left.mp (apart L a M b ne) xl xm)
    · have low := bound M (mem_sdiff.mpr ⟨hm,b⟩)
      simp only [c,a,b,ite_true,ite_false]; omega
    · have low := bound L (mem_sdiff.mpr ⟨hl,a⟩)
      simp only [c,a,b,ite_true,ite_false]; omega
    · simpa only [c,a,b,ite_false] using proper L (mem_sdiff.mpr ⟨hl,a⟩) M (mem_sdiff.mpr ⟨hm,b⟩) ne meet

/-- All cases except two intersecting exterior triples are settled by
a common reserved colour and the twelve-colour anchored bound. -/
theorem m24_colour_or_two_exterior_triples (size : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : Linear Q) (cover : Covers Q) (hF : F ∈ Q) (cF : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4)
    (budget : ∑ L ∈ Q.erase F, (L.card - 1) = 44)
    (p5 : count Q 2 ≤ 5) (q6 : count Q 4 ≤ 6) :
    EFL13Completion.Colorable Q ∨ ∃ T U : Line, T ≠ U ∧ T.card = 3 ∧ U.card = 3 ∧
      (T ∩ U).Nonempty ∧ m24_exterior Q F = {T,U} := by
  let E := m24_exterior Q F
  let X := E.filter (fun L => 3 ≤ L.card)
  let g : EFLLeeg15.Lineair Q := ⟨size,lin,cover⟩
  have total : ∑ L ∈ E, (L.card - 1) = 4 := m24_outer_weight g hF cF budget
  have subE : E ⊆ Q := (filter_subset _ _).trans (erase_subset _ _)
  have lower (L : Line) (hL : L ∈ E) : 1 ≤ L.card - 1 := by
    have := size L (subE hL)
    omega
  by_cases big : X.Nonempty
  · by_cases dis : ∀ L ∈ X, ∀ M ∈ X, L ≠ M → Disjoint L M
    · apply Or.inl
      have parts : X ∪ (E \ X) = E := union_sdiff_of_subset (filter_subset _ _)
      have apart : Disjoint X (E \ X) := disjoint_sdiff
      have ex := sum_union apart (f := fun L : Line => L.card - 1)
      rw [parts,total] at ex
      obtain ⟨L,hL⟩ := big
      have h3 := (mem_filter.mp hL).2
      have lo := single_le_sum (f := fun L : Line => L.card-1) (fun _ _ => Nat.zero_le _) hL
      have b : ∑ _L ∈ E \ X, 1 ≤ ∑ L ∈ E \ X, (L.card - 1) :=
        sum_le_sum (fun L hL => lower L (mem_sdiff.mp hL).1)
      rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at b
      have few : (E \ X).card ≤ 2 := by omega
      refine twelve_with_reserved_outside size lin cover hF cF rk p5 q6 (R := X) (filter_subset _ _) dis few ?_
      intro M hm
      obtain ⟨e,x⟩ := mem_sdiff.mp hm
      have n3 : ¬ 3 ≤ M.card := fun h => x (mem_filter.mpr ⟨e,h⟩)
      have := size M (subE e)
      omega
    · apply Or.inr
      push Not at dis
      obtain ⟨T,ht,U,hu,hne,hmeet⟩ := dis
      have htE := (mem_filter.mp ht).1
      have huE := (mem_filter.mp hu).1
      have ht3 := (mem_filter.mp ht).2
      have hu3 := (mem_filter.mp hu).2
      have s : ({T,U} : Family) ⊆ E := insert_subset htE (singleton_subset_iff.mpr huE)
      have e : (∑ L ∈ ({T,U} : Family), (L.card - 1)) + (∑ L ∈ E \ {T,U}, (L.card - 1)) = 4 := by
        have raw := sum_union (disjoint_sdiff (s := ({T,U} : Family)) (t := E)) (f := fun L : Line => L.card - 1)
        rw [union_sdiff_of_subset s,total] at raw
        exact raw.symm
      rw [sum_insert (by simpa using hne),sum_singleton] at e
      have c0 : E \ ({T,U} : Family) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro L hL
        have lo := single_le_sum (f := fun L : Line => L.card-1) (fun _ _ => Nat.zero_le _) hL
        have := lower L (mem_sdiff.mp hL).1
        omega
      refine ⟨T,U,hne,by omega,by omega,not_disjoint_iff_nonempty_inter.mp hmeet,?_⟩
      have u := union_sdiff_of_subset s
      simpa [c0] using u.symm
  · have allpair (L : Line) (hL : L ∈ E) : L.card = 2 := by
      have n : ¬ 3 ≤ L.card := fun b => big ⟨L,mem_filter.mpr ⟨hL,b⟩⟩
      have := size L (subE hL)
      omega
    have cE : E.card = 4 := by
      rw [sum_congr rfl (fun L hL => by rw [allpair L hL]),sum_const] at total
      simpa using total
    obtain ⟨L,hL,M,hM,d⟩ := (disjoint_pair_or_star cE allpair).resolve_right (m24_no_pair_star g hF cF p5 cE allpair)
    have diff : L ≠ M := by
      intro e
      subst M
      have lo := allpair L hL
      have em : L = ∅ := disjoint_self.mp d
      simp [em] at lo
    have sub : ({L,M} : Family) ⊆ E := insert_subset hL (singleton_subset_iff.mpr hM)
    apply Or.inl
    refine twelve_with_reserved_outside size lin cover hF cF rk p5 q6 (R := {L,M}) sub ?_ ?_ ?_
    · intro P hP N hN neq
      simp only [mem_insert,mem_singleton] at hP hN
      rcases hP with rfl | rfl <;> rcases hN with rfl | rfl
      · exact (neq rfl).elim
      · exact d
      · exact d.symm
      · exact (neq rfl).elim
    · rw [card_sdiff_of_subset sub,cE,card_pair diff]
    · exact fun P hP => allpair P (mem_sdiff.mp hP).1

end EFL13Geometry
