module
public import EFL13.ScoreKernel
public import EFL13.AnchorColour
public import EFL13.M20.Telling
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL13HeavyScore21
open Finset EFL13Geometry
variable {Q : Family}

private def star (A : Family) (x : Fin 13) : Family := A.filter (fun L => x ∈ L)
private def ofRank (A : Family) (k : K) : Family := A.filter (fun L => L.card = rank k)
private def number (Q : Family) (x : Fin 13) (k : K) := (ofRank (star Q x) k).card

private def kind (L : Line) : K := if L.card = 2 then 0 else if L.card = 3 then 1 else 2
private abbrev Ranks (Q : Family) := ∀ L ∈ Q, L.card = 2 ∨ L.card = 3 ∨ L.card = 5
private abbrev Profile (Q : Family) := ∀ k : K, count Q (rank k) = totals k

private theorem kind_spec {L : Line} (hr : L.card = 2 ∨ L.card = 3 ∨ L.card = 5) :
    L.card = rank (kind L) := by
  rcases hr with h | h | h <;> simp [kind,rank,vec,h]

private theorem kind_eq {L : Line} {k : K} (h : L.card = rank k) : kind L = k := by
  fin_cases k <;> simp [kind,rank,vec,h]

private theorem split_sum {M : Type*} [AddCommMonoid M] {A : Family}
    (rk : Ranks A) (w : Line → M) :
    (∑ L ∈ A, w L) = (∑ L ∈ ofRank A 0, w L) + (∑ L ∈ ofRank A 1, w L) +
      (∑ L ∈ ofRank A 2, w L) := by
  classical
  have one (L : Line) (hL : L ∈ A) :
      w L = (if L.card = rank 0 then w L else 0) +
        (if L.card = rank 1 then w L else 0) + (if L.card = rank 2 then w L else 0) := by
    rcases rk L hL with h | h | h <;> simp [rank,vec,h]
  rw [sum_congr rfl one, sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, ← sum_filter]
  rfl

private theorem sum_by_kind {M : Type*} [AddCommMonoid M] {A : Family}
    (rk : Ranks A) (w : Line → M) (values : K → M)
    (same : ∀ L ∈ A, ∀ k, L.card = rank k → w L = values k) :
    ∑ L ∈ A, w L = (ofRank A 0).card • values 0 +
      (ofRank A 1).card • values 1 + (ofRank A 2).card • values 2 := by
  have each (k : K) : (∑ L ∈ ofRank A k, w L) = (ofRank A k).card • values k := by
    have e : (∑ L ∈ ofRank A k, w L) = ∑ _L ∈ ofRank A k, values k :=
      sum_congr rfl (fun L hL => same L (mem_filter.mp hL).1 k (mem_filter.mp hL).2)
    rw [e,sum_const]
  rw [split_sum rk,each,each,each]

private theorem star_count (ranks : Ranks Q) (x : Fin 13) :
    (star Q x).card = number Q x 0 + number Q x 1 + number Q x 2 := by
  have e := sum_by_kind (A := star Q x) (fun L hL => ranks L (mem_filter.mp hL).1)
    (fun _ => (1 : Nat)) (fun _ => 1) (fun _ _ _ _ => rfl)
  simpa [sum_const,nsmul_eq_mul,number] using e

private theorem labels (h : EFLLeeg15.Lineair Q) (ranks : Ranks Q) (profile : Profile Q) :
    ∃ a : Fin 13 → T, ∀ x j, uses (a x) j = number Q x j := by
  have helper (x : Fin 13) : ∃ i : T, ∀ j, uses i j = number Q x j := by
    have weight := EFLLeeg15.graadL h x
    change (∑ L ∈ star Q x, (L.card - 1)) = 12 at weight
    have e := sum_by_kind (A := star Q x) (fun L hL => ranks L (mem_filter.mp hL).1)
      (fun L => L.card - 1) (fun k => rank k - 1) (fun _ _ _ hk => by rw [hk])
    rw [e] at weight
    simp only [nsmul_eq_mul, Nat.cast_id, rank, vec] at weight
    change number Q x 0 * 1 + number Q x 1 * 2 + number Q x 2 * 4 = 12 at weight
    have pp (j : K) : number Q x j ≤ totals j := by
      have inc : ofRank (star Q x) j ⊆ ofRank Q j := fun L hL =>
        mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hL).1).1,(mem_filter.mp hL).2⟩
      have b := card_le_card inc
      change number Q x j ≤ count Q (rank j) at b
      rwa [profile] at b
    have lo := pp 0
    have hi := pp 2
    change number Q x 0 ≤ 3 at lo
    change number Q x 2 ≤ 3 at hi
    obtain ⟨i,hi⟩ := type_sound lo (by omega : number Q x 1 ≤ 6) hi (by omega)
    exact ⟨i,fun j => by fin_cases j <;> simp [uses,vec,hi]⟩
  choose s hs using helper
  exact ⟨s,hs⟩

private theorem neighbor_upper (L : Line) (hL : L ∈ Q) :
    (EFLCritical.neighbors Q L).card ≤ ∑ x ∈ L, ((star Q x).card - 1) := by
  have incl : EFLCritical.neighbors Q L ⊆ L.biUnion (fun x => (star Q x).erase L) := by
    intro M hM
    obtain ⟨hM,x,hx⟩ := mem_filter.mp hM
    obtain ⟨hxL,hxM⟩ := mem_inter.mp hx
    obtain ⟨hne,hQ⟩ := mem_erase.mp hM
    exact mem_biUnion.mpr ⟨x,hxL,mem_erase.mpr ⟨hne,mem_filter.mpr ⟨hQ,hxM⟩⟩⟩
  have b := (card_le_card incl).trans card_biUnion_le
  have e : (∑ x ∈ L, ((star Q x).erase L).card) = ∑ x ∈ L, ((star Q x).card - 1) := by
    refine sum_congr rfl (fun x hx => ?_)
    exact card_erase_of_mem (show L ∈ star Q x from mem_filter.mpr ⟨hL,hx⟩)
  rwa [e] at b

private theorem line_capacity (lin : Linear Q) (profile : Profile Q) {L : Line} (hL : L ∈ Q)
    {k : K} (hk : L.card = rank k) (j : K) :
    ∑ x ∈ L, number Q x j ≤ allowance k j := by
  let A := ofRank Q j
  have swap : (∑ x ∈ L, number Q x j) = ∑ M ∈ A, (L ∩ M).card := by
    have eq (x : Fin 13) : ofRank (star Q x) j = A.filter (fun M => x ∈ M) := by
      simp [ofRank,star,A,filter_filter,and_comm]
    simp only [number,eq,card_eq_sum_ones,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl (fun _ _ => ?_)
    rw [← sum_filter,filter_mem_eq_inter]
  have small (M : Line) (hM : M ∈ A) (ne : L ≠ M) : (L ∩ M).card ≤ 1 :=
    lin L hL M (mem_filter.mp hM).1 ne
  have ca : A.card = totals j := profile j
  rw [swap]
  by_cases eq : k = j
  · subst j
    have m : L ∈ A := mem_filter.mpr ⟨hL,hk⟩
    have b : ∑ M ∈ A.erase L, (L ∩ M).card ≤ ∑ _M ∈ A.erase L, 1 := by
      apply sum_le_sum
      intro M hM
      exact small M (mem_erase.mp hM).2 (mem_erase.mp hM).1.symm
    rw [sum_const,card_erase_of_mem m,ca] at b
    have e := sum_erase_add A (fun M => (L ∩ M).card) m
    rw [inter_self,hk] at e
    simp only [allowance,ite_true]
    fin_cases k <;> simp [totals,rank,vec] at b e ⊢ <;> omega
  · have no : L ∉ A := by
      intro h
      exact eq ((kind_eq hk).symm.trans (kind_eq (mem_filter.mp h).2))
    have b : ∑ M ∈ A, (L ∩ M).card ≤ ∑ _M ∈ A, 1 := by
      apply sum_le_sum
      intro M hM
      exact small M hM (fun he => no (he ▸ hM))
    simpa [allowance,eq,sum_const,ca] using b

private theorem sum_toList {M : Type*} [AddCommMonoid M] (L : Line) (w : Fin 13 → M) :
    (L.toList.map w).sum = ∑ x ∈ L, w x := by
  simp

private def geomScore (a : Fin 13 → T) (L : Line) : Int :=
  constant (kind L) + ∑ x ∈ L, mu (a x) (kind L)

private theorem local_score (lin : Linear Q) (rankQ : Ranks Q) (profile : Profile Q)
    {a : Fin 13 → T} (ha : ∀ x j, uses (a x) j = number Q x j) {L : Line} (hL : L ∈ Q) :
    (if 13 ≤ (EFLCritical.neighbors Q L).card then (1 : Int) else 0) ≤ geomScore a L := by
  let l := L.toList.map a
  let k := kind L
  have hk : L.card = rank k := kind_spec (rankQ L hL)
  have length : l.length = rank k := by simpa [l] using hk
  have present (i : T) (hi : i ∈ l) : 0 < uses i k := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    have hm : L ∈ ofRank (star Q x) k := mem_filter.mpr
      ⟨mem_filter.mpr ⟨hL,mem_toList.mp hx⟩,hk⟩
    rw [ha]
    exact card_pos.mpr ⟨L,hm⟩
  have counts (j : K) : (l.map (fun i => uses i j)).sum ≤ allowance k j := by
    simp only [l,List.map_map,Function.comp_apply,ha,sum_toList]
    exact line_capacity lin profile hL hk j
  have degree : (EFLCritical.neighbors Q L).card ≤ (l.map neighbors).sum := by
    simp only [l,List.map_map,Function.comp_apply,sum_toList,neighbors,ha,← star_count rankQ]
    exact neighbor_upper L hL
  have cert := score_bound length present counts
  have eq : score k l = geomScore a L := by
    simp [score,l,k,geomScore,List.map_map,Function.comp_def]
  rw [eq] at cert
  split_ifs at cert ⊢ <;> omega

private theorem global_score (ranks : Ranks Q) (profile : Profile Q)
    {a : Fin 13 → T} (ha : ∀ x j, uses (a x) j = number Q x j) :
    ∑ L ∈ Q, geomScore a L = 12 := by
  have C := sum_by_kind ranks (fun L => constant (kind L)) constant
    (fun _ _ _ h => congrArg constant (kind_eq h))
  change (∑ L ∈ Q, constant (kind L)) =
    count Q (rank 0) • constant 0 + count Q (rank 1) • constant 1 +
      count Q (rank 2) • constant 2 at C
  rw [profile,profile,profile] at C
  change (∑ L ∈ Q, constant (kind L)) = 90 at C
  have point (x : Fin 13) : ∑ L ∈ star Q x, mu (a x) (kind L) = -6 := by
    have b := sum_by_kind (A := star Q x) (fun L hL => ranks L (mem_filter.mp hL).1)
      (fun L => mu (a x) (kind L)) (mu (a x)) (fun _ _ _ h => congrArg (mu (a x)) (kind_eq h))
    change _ = (number Q x 0) • mu (a x) 0 +
      (number Q x 1) • mu (a x) 1 + (number Q x 2) • mu (a x) 2 at b
    rw [← ha,← ha,← ha] at b
    simp only [nsmul_eq_mul] at b
    exact b.trans (weight_sound (a x))
  have incid :
      (∑ L ∈ Q, ∑ x ∈ L, mu (a x) (kind L)) =
        ∑ x : Fin 13, ∑ L ∈ star Q x, mu (a x) (kind L) := by
    simp only [star,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl (fun L _ => ?_)
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp only [geomScore,sum_add_distrib]
  rw [C,incid]
  simp only [point,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  decide

private theorem high_bound (h : EFLLeeg15.Lineair Q) (ranks : Ranks Q) (profile : Profile Q) :
    (Q.filter (fun L => 13 ≤ (EFLCritical.neighbors Q L).card)).card ≤ 12 := by
  obtain ⟨a,ha⟩ := labels h ranks profile
  have b := sum_le_sum (fun L hL => local_score h.linear ranks profile ha hL)
  rw [global_score ranks profile ha,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at b
  exact Int.ofNat_le.mp b

private theorem ranks_of_counts (size : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (q0 : count Q 4 = 0) : Ranks Q := by
  intro L hL
  have n4 : L.card ≠ 4 := by
    intro h
    have m : L ∈ Q.filter (fun K => K.card = 4) := mem_filter.mpr ⟨hL,h⟩
    have hc := card_pos.mpr ⟨L,m⟩
    change 0 < count Q 4 at hc
    omega
  have := size L hL
  have := cap L hL
  omega

/-- Sharp upper bound on the number of degree-at-least-thirteen lines
in the exact twenty-one-line residual profile. -/
theorem m21_p3_t15_q0_f3_high_le_twelve (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cover : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (p3 : count Q 2 = 3) (t15 : count Q 3 = 15) (q0 : count Q 4 = 0) (f3 : count Q 5 = 3) :
    (Q.filter (fun L => 13 ≤ (EFLCritical.neighbors Q L).card)).card ≤ 12 := by
  apply high_bound (⟨size,lin,cover⟩ : EFLLeeg15.Lineair Q) (ranks_of_counts size cap q0)
  intro k
  fin_cases k
  · exact p3
  · exact t15
  · exact f3

theorem m21_p3_t15_q0_f3_colorable (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cover : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (p3 : count Q 2 = 3) (t15 : count Q 3 = 15) (q0 : count Q 4 = 0) (f3 : count Q 5 = 3) :
    EFL13Completion.Colorable Q := by
  suffices color : EFLCritical.Colorable Q 13 by
    obtain ⟨c,bound,proper⟩ := color
    refine ⟨fun L => ⟨c L.val,bound _ L.property⟩, ?_⟩
    intro L M ne meet eq
    obtain ⟨x,hx,hy⟩ := meet
    exact proper _ L.property _ M.property (fun e => ne (Subtype.ext e))
      ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩ (congrArg Fin.val eq)
  by_contra bad
  obtain ⟨H, sub, badH, _, critical⟩ := EFLCritical.critical_core Q bad
  have inc : H ⊆ Q.filter (fun L => 13 ≤ (EFLCritical.neighbors Q L).card) := by
    intro L hL
    have subN : EFLCritical.neighbors H L ⊆ EFLCritical.neighbors Q L := by
      intro M hM
      obtain ⟨hM,meet⟩ := mem_filter.mp hM
      obtain ⟨ne,hH⟩ := mem_erase.mp hM
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,sub hH⟩,meet⟩
    exact mem_filter.mpr ⟨sub hL,(critical L hL).trans (card_le_card subN)⟩
  have bound := (card_le_card inc).trans (m21_p3_t15_q0_f3_high_le_twelve size lin cover cap p3 t15 q0 f3)
  have big := EFLCritical.lt_card_of_bad H badH
  omega


end EFL13HeavyScore21
