module
public import EFL13.BuitenGewicht24
@[expose] public section

namespace EFL13M25TwoQuads
open Finset EFL13Geometry
variable {Q H : Family} {F : Line}

abbrev star := m24_star
abbrev atRank := m24_atRank
abbrev rowRank := m24_rowRank
abbrev anchored := m24_anchored
abbrev exterior := m24_exterior

theorem mem_left {L : Line} (h : L ∈ anchored Q F) : L ∈ Q.erase F := (mem_filter.mp h).1
theorem mem_right {L : Line} (h : L ∈ exterior Q F) : L ∈ Q.erase F := (mem_filter.mp h).1

theorem neigh_mono (sub : H ⊆ Q) (L : Line) :
    EFLCritical.neighbors H L ⊆ EFLCritical.neighbors Q L := by
  intro M hm
  obtain ⟨h,meet⟩ := mem_filter.mp hm
  obtain ⟨ne,inside⟩ := mem_erase.mp h
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,sub inside⟩,meet⟩

private theorem incidence (A : Family) (S : Line) (w : Line → Nat) :
    (∑ x ∈ S, ∑ L ∈ star A x, w L) = ∑ L ∈ A, (S ∩ L).card * w L := by
  simp only [m24_star,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun L _ => ?_)
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,Nat.cast_id]

theorem rank_incidence (A : Family) (S : Line) (k : Nat) :
    (∑ x ∈ S, (rowRank A x k).card) = ∑ L ∈ atRank A k, (S ∩ L).card := by
  have eq (x : Fin 13) : rowRank A x k = star (atRank A k) x := by
    simp [m24_rowRank,m24_atRank,m24_star,filter_filter,and_comm]
  have h := incidence (atRank A k) S (fun _ => 1)
  simp only [eq,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at h ⊢
  exact h

theorem anchored_rank_sum (lin : Linear Q) (hF : F ∈ Q) (k : Nat) :
    (∑ x ∈ F, (rowRank (anchored Q F) x k).card) = (atRank (anchored Q F) k).card := by
  rw [rank_incidence]
  have h : ∀ L ∈ atRank (anchored Q F) k, (F ∩ L).card = 1 := by
    intro L hL
    obtain ⟨a,_⟩ := mem_filter.mp hL
    obtain ⟨ne,q⟩ := mem_erase.mp (mem_left a)
    have upper := lin F hF L q ne.symm
    obtain ⟨x, xl, xf⟩ := not_disjoint_iff.mp (mem_filter.mp a).2
    have low := card_pos.mpr ⟨x,mem_inter.mpr ⟨xf,xl⟩⟩
    omega
  rw [sum_congr rfl h,sum_const]
  simp

theorem rank_le {A : Family} (sub : A ⊆ Q) (k : Nat) : (atRank A k).card ≤ count Q k := by
  exact card_le_card (filter_subset_filter _ sub)

theorem exterior_weight (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (f5 : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4)
    (budget : ∑ L ∈ Q.erase F, (L.card - 1) = 45) :
    (∑ L ∈ exterior Q F, (L.card - 1)) = 5 := by
  have inward := incidence (anchored Q F) F (fun L => L.card-1)
  have w (x : Fin 13) (hx : x ∈ F) : (∑ L ∈ star (anchored Q F) x, (L.card-1)) = 8 := by
    have e := m24_sum_rank (A := star (anchored Q F) x) (fun L hL => rk L (mem_left (mem_filter.mp hL).1)) (fun k => k - 1)
    have h := (m24_row_arithmetic g hF f5 rk hx).2
    exact e.trans (by
      change (m24_atRank (m24_star (m24_anchored Q F) x) 2).card * 1 +
        (m24_atRank (m24_star (m24_anchored Q F) x) 3).card * 2 +
        (m24_atRank (m24_star (m24_anchored Q F) x) 4).card * 3 = 8
      simpa only [m24_rowRank,Nat.mul_one,Nat.one_mul,Nat.mul_comm] using h)
  rw [sum_congr rfl w,sum_const,f5] at inward
  change 40 = _ at inward
  have each (L : Line) (hL : L ∈ anchored Q F) : (F ∩ L).card = 1 := by
    obtain ⟨ne,hl⟩ := mem_erase.mp (mem_left hL)
    have hi := g.linear F hF L hl ne.symm
    obtain ⟨x,xl,xf⟩ := not_disjoint_iff.mp (mem_filter.mp hL).2
    have lo := card_pos.mpr ⟨x, mem_inter.mpr ⟨xf,xl⟩⟩
    omega
  rw [sum_congr rfl (fun L hl => by rw [each L hl,one_mul])] at inward
  have e := sum_union (m24_split_around Q F).2 (f := fun L : Line => L.card-1)
  rw [(m24_split_around Q F).1,budget,← inward] at e
  change 45 = 40 + ∑ L ∈ exterior Q F, (L.card - 1) at e
  omega

private theorem pair_split_budget (p5 : count Q 2 ≤ 5) :
    (atRank (anchored Q F) 2).card + (atRank (exterior Q F) 2).card ≤ 5 := by
  have dis := (m24_split_around Q F).2.mono
    (filter_subset (fun L : Line => L.card = 2) _) (filter_subset (fun L : Line => L.card = 2) _)
  have inc : atRank (anchored Q F) 2 ∪ atRank (exterior Q F) 2 ⊆ atRank Q 2 := by
    intro L hL
    rcases mem_union.mp hL with a | b
    · exact mem_filter.mpr ⟨(mem_erase.mp (mem_left (mem_filter.mp a).1)).2,(mem_filter.mp a).2⟩
    · exact mem_filter.mpr ⟨(mem_erase.mp (mem_right (mem_filter.mp b).1)).2,(mem_filter.mp b).2⟩
  have b := card_le_card inc
  change Disjoint (atRank (anchored Q F) 2) (atRank (exterior Q F) 2) at dis
  rw [card_union_of_disjoint dis] at b
  exact b.trans p5

theorem exterior_point (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (f5 : F.card = 5)
    {x : Fin 13} (hx : x ∉ F) :
    (∑ L ∈ star (exterior Q F) x, (L.card-1)) ≤ 2 + (rowRank (anchored Q F) x 2).card := by
  let A := anchored Q F
  let E := exterior Q F
  have part : star A x ∪ star E x = star Q x := by
    ext L
    simp only [m24_star,mem_union,mem_filter]
    constructor
    · rintro (⟨a,z⟩ | ⟨b,z⟩)
      · exact ⟨(mem_erase.mp (mem_left a)).2,z⟩
      · exact ⟨(mem_erase.mp (mem_right b)).2,z⟩
    · rintro ⟨hL,hxL⟩
      have ne : L ≠ F := fun e => hx (e ▸ hxL)
      have hd : L ∈ A ∪ E := by
        change L ∈ anchored Q F ∪ exterior Q F
        rw [(m24_split_around Q F).1]
        exact mem_erase.mpr ⟨ne,hL⟩
      exact (mem_union.mp hd).imp (fun a => ⟨a,hxL⟩) (fun b => ⟨b,hxL⟩)
  have dis : Disjoint (star A x) (star E x) := (m24_split_around Q F).2.mono (filter_subset _ _) (filter_subset _ _)
  have b := sum_union dis (f := fun L : Line => L.card-1)
  rw [part,show (∑ L ∈ star Q x, (L.card-1)) = 12 from EFLLeeg15.graadL g x] at b
  have lo : ∑ _L ∈ star A x, 2 ≤
      ∑ L ∈ star A x, ((L.card-1) + if L.card=2 then 1 else 0) := by
    apply sum_le_sum
    intro L hL
    have := g.size L (mem_erase.mp (mem_left (mem_filter.mp hL).1)).2
    split <;> omega
  rw [sum_const,show (star A x).card = 5 from m24_outside_card g hF f5 hx,
    sum_add_distrib,← sum_filter,sum_const] at lo
  simp only [nsmul_eq_mul,Nat.cast_id,mul_one] at lo
  change 5 * 2 ≤ (∑ L ∈ star A x, (L.card-1)) + (rowRank A x 2).card at lo
  change (∑ L ∈ star E x, (L.card-1)) ≤ 2 + (rowRank A x 2).card
  omega

private theorem pair_external_neigh (g : EFLLeeg15.Lineair Q) (f5 : F.card = 5)
    (hq : H ⊆ Q) {L : Line} (lE : L ∈ exterior Q F) (l2 : L.card = 2) :
    (EFLCritical.neighbors H L).card ≤ 10 + (EFLCritical.neighbors H L ∩ exterior Q F).card := by
  let A := anchored Q F
  let E := exterior Q F
  let B := EFLCritical.neighbors H L
  have incl : B ⊆ L.biUnion (star A) ∪ (B ∩ E) := by
    intro M hM
    obtain ⟨he,z,hz⟩ := mem_filter.mp hM
    obtain ⟨l,m⟩ := mem_inter.mp hz
    obtain ⟨_,hH⟩ := mem_erase.mp he
    have neF : M ≠ F := fun eq => disjoint_left.mp (mem_filter.mp lE).2 l (eq ▸ m)
    have parts : M ∈ A ∪ E := by
      change M ∈ anchored Q F ∪ exterior Q F
      rw [(m24_split_around Q F).1]
      exact mem_erase.mpr ⟨neF,hq hH⟩
    rcases mem_union.mp parts with a | e
    · exact mem_union_left _ (mem_biUnion.mpr ⟨z,l,mem_filter.mpr ⟨a,m⟩⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hM,e⟩)
  have each (x : Fin 13) (hx : x ∈ L) : (star A x).card ≤ 5 := by
    have out : x ∉ F := fun h => disjoint_left.mp (mem_filter.mp lE).2 hx h
    have b := EFLReserveRows.row_outside g
      (fun N hN => (mem_erase.mp (mem_left hN)).2) (fun N hN => (mem_filter.mp hN).2) out
    rwa [f5] at b
  have rows := (card_biUnion_le (s := L) (t := star A)).trans (sum_le_sum each)
  rw [sum_const,l2] at rows
  change (L.biUnion (star A)).card ≤ 10 at rows
  exact (card_le_card incl).trans ((card_union_le _ _).trans (Nat.add_le_add_right rows _))

private theorem exterior_pair_small_of_five (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q)
    (f5 : F.card = 5) (p5 : count Q 2 ≤ 5) (e5 : (exterior Q F).card = 5)
    (allpair : ∀ L ∈ exterior Q F, L.card = 2)
    {L : Line} (lE : L ∈ exterior Q F) :
    (EFLCritical.neighbors (exterior Q F) L).card ≤ 2 := by
  let A := anchored Q F
  let E := exterior Q F
  have ea : atRank E 2 = E := filter_true_of_mem (fun L hL => allpair L hL)
  have noPair : (atRank A 2).card = 0 := by
    have b := pair_split_budget (F := F) p5
    change (atRank A 2).card + (atRank E 2).card ≤ 5 at b
    rw [ea,e5] at b
    omega
  have stars (x : Fin 13) (hx : x ∉ F) : (star E x).card ≤ 2 := by
    have b := exterior_point g hF f5 hx
    have loc : (rowRank A x 2).card ≤ (atRank A 2).card :=
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    have weights : (∑ M ∈ star E x, (M.card-1)) = (star E x).card := by
      rw [sum_congr rfl (fun M hm => by rw [allpair M (mem_filter.mp hm).1]),sum_const]
      simp
    change (∑ M ∈ star E x, (M.card-1)) ≤ 2 + (rowRank A x 2).card at b
    rw [weights] at b
    omega
  have l2 := allpair L lE
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp l2
  have hx : x ∈ ({x,y} : Line) := by simp
  have hy : y ∈ ({x,y} : Line) := by simp
  have d := (mem_filter.mp lE).2
  have sx := stars x (fun p => disjoint_left.mp d hx p)
  have sy := stars y (fun p => disjoint_left.mp d hy p)
  have incl : EFLCritical.neighbors E {x,y} ⊆ (star E x).erase {x,y} ∪ (star E y).erase {x,y} := by
    intro M hm
    obtain ⟨he,z,hz⟩ := mem_filter.mp hm
    obtain ⟨ne,em⟩ := mem_erase.mp he
    obtain ⟨zl,zm⟩ := mem_inter.mp hz
    rcases mem_insert.mp zl with rfl | zl
    · exact mem_union_left _ (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨em,zm⟩⟩)
    · rw [mem_singleton.mp zl] at zm
      exact mem_union_right _ (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨em,zm⟩⟩)
  have b := (card_le_card incl).trans (card_union_le _ _)
  have mx : {x,y} ∈ star E x := mem_filter.mpr ⟨lE,hx⟩
  have my : {x,y} ∈ star E y := mem_filter.mpr ⟨lE,hy⟩
  rw [card_erase_of_mem mx,card_erase_of_mem my] at b
  change (EFLCritical.neighbors E {x,y}).card ≤ 2
  omega

/-- No pair line outside the anchor survives in a 13-critical family. -/
theorem exterior_pairs_omitted (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (f5 : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4)
    (p5 : count Q 2 ≤ 5) (weight : ∑ L ∈ exterior Q F, (L.card - 1) = 5)
    (sub : H ⊆ Q) (crit : ∀ L ∈ H, 13 ≤ (EFLCritical.neighbors H L).card)
    {L : Line} (lE : L ∈ exterior Q F) (l2 : L.card = 2) : L ∉ H := by
  intro lH
  let A := anchored Q F
  let E := exterior Q F
  have erank (L : Line) (hL : L ∈ E) := rk L (mem_right hL)
  have countE : E.card = (atRank E 2).card + (atRank E 3).card + (atRank E 4).card := by
    simpa [sum_const,nsmul_eq_mul] using m24_sum_rank erank (fun _=>1)
  have weighted : (atRank E 2).card + 2*(atRank E 3).card + 3*(atRank E 4).card = 5 := by
    have w := m24_sum_rank erank (fun k => k-1)
    change (∑ L ∈ E, (L.card-1)) =
      (atRank E 2).card * 1 + (atRank E 3).card * 2 + (atRank E 4).card * 3 at w
    change (∑ L ∈ E, (L.card-1)) = 5 at weight
    omega
  let D (P : Line) := EFLCritical.neighbors H P ∩ E
  have inside (P : Line) : D P ⊆ E.erase P := by
    intro M h
    obtain ⟨hn,e⟩ := mem_inter.mp h
    exact mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hn).1).1,e⟩
  have many (P : Line) (pE : P ∈ E) (pH : P ∈ H) (p2 : P.card = 2) : 3 ≤ (D P).card := by
    have h := pair_external_neigh g f5 sub pE p2
    have b := crit P pH
    change _ ≤ 10 + (D P).card at h
    omega
  have low := many L lE lH l2
  have bound := card_le_card (inside L)
  have lE' : L ∈ E := lE
  rw [card_erase_of_mem lE'] at bound
  by_cases e5 : E.card = 5
  · have allpair (M : Line) (hm : M ∈ E) : M.card = 2 := by
      have e2 : (atRank E 2).card = E.card := by omega
      have eq : atRank E 2 = E := eq_of_subset_of_card_le (filter_subset _ _) e2.ge
      have hM : M ∈ atRank E 2 := by rw [eq]; exact hm
      exact (mem_filter.mp hM).2
    have incl : D L ⊆ EFLCritical.neighbors E L := by
      intro M h
      obtain ⟨hn,e⟩ := mem_inter.mp h
      obtain ⟨her,meet⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp her).1,e⟩,meet⟩
    have := (card_le_card incl).trans (exterior_pair_small_of_five g hF f5 p5 e5 allpair lE)
    omega
  have e4 : E.card = 4 := by omega
  have e3 : (atRank E 3).card = 1 := by omega
  have pairs3 : (atRank E 2).card = 3 := by omega
  have pA2 : (atRank A 2).card ≤ 2 := by
    have h := pair_split_budget (F := F) p5
    change (atRank A 2).card + (atRank E 2).card ≤ 5 at h
    omega
  obtain ⟨T,ht⟩ := card_eq_one.mp e3
  obtain ⟨tE,t3⟩ := mem_filter.mp (ht ▸ mem_singleton_self T)
  have all_neighbours (P : Line) (pE : P ∈ E) (pH : P ∈ H) (p2 : P.card = 2) :
      D P = E.erase P := by
    apply eq_of_subset_of_card_le (inside P)
    rw [card_erase_of_mem pE,e4]
    exact many P pE pH p2
  have EsubH : E ⊆ H := by
    intro M hm
    by_cases ne : M = L
    · exact ne ▸ lH
    · have hM : M ∈ D L := by rw [all_neighbours L lE lH l2]; exact mem_erase.mpr ⟨ne,hm⟩
      exact (mem_erase.mp (mem_filter.mp (mem_inter.mp hM).1).1).2
  have meet (P : Line) (p : P ∈ atRank E 2) : (T ∩ P).Nonempty := by
    obtain ⟨pE,p2⟩ := mem_filter.mp p
    have ne : T ≠ P := fun e => by rw [e,p2] at t3; omega
    have hT : T ∈ D P := by
      rw [all_neighbours P pE (EsubH pE) p2]
      exact mem_erase.mpr ⟨ne,tE⟩
    simpa [inter_comm] using (mem_filter.mp (mem_inter.mp hT).1).2
  have lower : 3 ≤ ∑ x ∈ T, (rowRank E x 2).card := by
    rw [rank_incidence]
    have b : ∑ _P ∈ atRank E 2, 1 ≤ ∑ P ∈ atRank E 2, (T ∩ P).card :=
      sum_le_sum (fun P p => card_pos.mpr (meet P p))
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,pairs3] at b
    exact b
  have comparison (x : Fin 13) (hx : x ∈ T) : (rowRank E x 2).card ≤ (rowRank A x 2).card := by
    have out : x ∉ F := fun h => disjoint_left.mp (mem_filter.mp tE).2 hx h
    have pb := exterior_point g hF f5 out
    have inS : T ∈ star E x := mem_filter.mpr ⟨tE,hx⟩
    have e := sum_erase_add (star E x) (fun M => M.card-1) inS
    have b : ∑ _M ∈ rowRank E x 2, 1 ≤ ∑ M ∈ (star E x).erase T, (M.card-1) := by
      have sub' : rowRank E x 2 ⊆ (star E x).erase T := by
        intro M hm
        obtain ⟨hM,h2⟩ := mem_filter.mp hm
        exact mem_erase.mpr ⟨fun eq => by rw [eq,t3] at h2; omega,hM⟩
      have v := sum_le_sum_of_subset_of_nonneg sub'
        (f := fun M : Line => M.card-1) (fun _ _ _ => Nat.zero_le _)
      rwa [sum_congr rfl (fun M hM => by rw [(mem_filter.mp hM).2])] at v
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at b
    change (∑ M ∈ star E x, (M.card-1)) ≤ 2 + (rowRank A x 2).card at pb
    rw [t3] at e
    omega
  have upper : (∑ x ∈ T, (rowRank A x 2).card) ≤ (atRank A 2).card := by
    rw [rank_incidence]
    have hi : ∑ M ∈ atRank A 2, (T ∩ M).card ≤ ∑ _M ∈ atRank A 2, 1 := by
      apply sum_le_sum
      intro M hm
      obtain ⟨a,m2⟩ := mem_filter.mp hm
      have ne : T ≠ M := fun e => by rw [e,m2] at t3; omega
      exact g.linear T (mem_erase.mp (mem_right tE)).2 M (mem_erase.mp (mem_left a)).2 ne
    simpa using hi
  have conflict := (lower.trans (sum_le_sum comparison)).trans (upper.trans pA2)
  omega

end EFL13M25TwoQuads
