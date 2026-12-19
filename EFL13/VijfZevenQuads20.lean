module
public import EFL13.AnchorColour
public import EFL13.M20.Telling
@[expose] public section

namespace EFL13Geometry
open Finset
variable {Q : Family} {F : Line}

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

private theorem all_meet (h : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (cF : F.card = 5)
    (budget : ∑ L ∈ Q.erase F, (L.card - 1) = 40) :
    ∀ L ∈ Q.erase F, ¬ Disjoint L F := by
  have e : (∑ x ∈ F, ∑ L ∈ star (Q.erase F) x, (L.card - 1)) = 40 := by
    rw [sum_congr rfl (fun x hx => anchor_weight h hF cF hx), sum_const, cF]
    rfl
  have incidence :
      (∑ x ∈ F, ∑ L ∈ star (Q.erase F) x, (L.card - 1)) =
        ∑ L ∈ Q.erase F, (F ∩ L).card * (L.card - 1) := by
    simp only [star, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl (fun L _ => ?_)
    rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, Nat.cast_id]
  have cap (L : Line) (hL : L ∈ Q.erase F) : (F ∩ L).card * (L.card - 1) ≤ L.card - 1 := by
    have hi := h.linear F hF L (mem_erase.mp hL).2 (mem_erase.mp hL).1.symm
    simpa using Nat.mul_le_mul_right (L.card - 1) hi
  intro L hL d
  have zero : (F ∩ L).card = 0 := by rw [disjoint_iff_inter_eq_empty.mp d.symm]; simp
  have h2 := h.size L (mem_erase.mp hL).2
  have sub := sum_le_sum (s := (Q.erase F).erase L) (fun K hK => cap K (mem_erase.mp hK).2)
  have ex := sum_erase_add (Q.erase F) (fun K : Line => (F ∩ K).card * (K.card - 1)) hL
  have ey := sum_erase_add (Q.erase F) (fun K : Line => K.card - 1) hL
  rw [zero, zero_mul, ← incidence, e] at ex
  rw [budget] at ey
  omega

private theorem anchor_degree (h : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (cF : F.card = 5)
    {x : Fin 13} (hx : x ∈ F) :
    2 * ((star Q x).card - 1) ≤ 8 + ((star (Q.erase F) x).filter (fun L => L.card = 2)).card := by
  let S := star (Q.erase F) x
  have e : (star Q x).erase F = S := by
    ext L
    simp [star, S, and_assoc]
  have cS : S.card = (star Q x).card - 1 := by
    rw [← e, card_erase_of_mem (show F ∈ star Q x from mem_filter.mpr ⟨hF,hx⟩)]
  have lo : ∑ _L ∈ S, 2 ≤ ∑ L ∈ S, ((L.card - 1) + if L.card = 2 then 1 else 0) := by
    apply sum_le_sum
    intro L hL
    have h2 := h.size L (mem_erase.mp (mem_filter.mp hL).1).2
    split <;> omega
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, cS, sum_add_distrib, ← sum_filter, sum_const,
    nsmul_eq_mul, Nat.cast_id, mul_one] at lo
  have eq : ∑ L ∈ S, (L.card - 1) = 8 := anchor_weight h hF cF hx
  rw [eq] at lo
  simpa [mul_comm 2] using lo

private theorem exterior_degree (h : EFLLeeg15.Lineair Q) (cF : F.card = 5)
    (meet : ∀ L ∈ Q.erase F, ¬ Disjoint L F) {x : Fin 13} (hx : x ∉ F) :
    (star Q x).card ≤ 5 := by
  have witness : ∀ L ∈ star Q x, ∃ a : Fin 13, a ∈ F ∧ a ∈ L := by
    intro L hL
    obtain ⟨hQ,hxL⟩ := mem_filter.mp hL
    have hne : L ≠ F := fun e => hx (e ▸ hxL)
    obtain ⟨a, aL, aF⟩ := not_disjoint_iff.mp (meet L (mem_erase.mpr ⟨hne,hQ⟩))
    exact ⟨a,aF,aL⟩
  choose! a ha using witness
  have le : (star Q x).card ≤ F.card := by
    apply card_le_card_of_injOn a
    · exact fun L hL => (ha L hL).1
    · intro L hL M hM eq
      obtain ⟨hL,hxL⟩ := mem_filter.mp hL
      obtain ⟨hM,hxM⟩ := mem_filter.mp hM
      have mL : L ∈ star Q x := mem_filter.mpr ⟨hL,hxL⟩
      have mM : M ∈ star Q x := mem_filter.mpr ⟨hM,hxM⟩
      exact EFLLeeg15.uniekL h hL hM (x := a L) (y := x) (fun he => hx (he ▸ (ha L mL).1))
        (ha L mL).2 hxL (eq ▸ (ha M mM).2) hxM
  rwa [cF] at le

private def atRank (A : Family) (k : Nat) : Family := A.filter (fun L => L.card = k)

private def row (Q : Family) (F : Line) (x : Fin 13) (k : Nat) : Family :=
  atRank (star (Q.erase F) x) k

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

private theorem row_eq (h : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (cF : F.card = 5)
    (bounds : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4) {x : Fin 13} (hx : x ∈ F) :
    (row Q F x 2).card + 2 * (row Q F x 3).card + 3 * (row Q F x 4).card = 8 := by
  have b : ∀ L ∈ star (Q.erase F) x, 2 ≤ L.card ∧ L.card ≤ 4 :=
    fun L hL => bounds L (mem_filter.mp hL).1
  have e := sum_rank b (fun k => k - 1)
  have w := anchor_weight h hF cF hx
  change _ = (row Q F x 2).card * 1 + (row Q F x 3).card * 2 + (row Q F x 4).card * 3 at e
  omega

private theorem row_sum (lin : Linear Q) (hF : F ∈ Q)
    (meet : ∀ L ∈ Q.erase F, ¬ Disjoint L F) (k : Nat) :
    ∑ x ∈ F, (row Q F x k).card = (atRank (Q.erase F) k).card := by
  let A := atRank (Q.erase F) k
  have e (x : Fin 13) : row Q F x k = A.filter (fun L => x ∈ L) := by
    simp [row, star, A, atRank, filter_filter, and_comm]
  have count : (∑ x ∈ F, (A.filter (fun L => x ∈ L)).card) =
      ∑ L ∈ A, (F ∩ L).card := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl (fun L _ => ?_)
    rw [← sum_filter, filter_mem_eq_inter]
  simp only [e]
  rw [count]
  calc
    _ = ∑ _L ∈ A, 1 := by
      refine sum_congr rfl (fun L hL => ?_)
      obtain ⟨hne,hQ⟩ := mem_erase.mp (mem_filter.mp hL).1
      have le := lin F hF L hQ hne.symm
      obtain ⟨x,hxL,hxF⟩ := not_disjoint_iff.mp (meet L (mem_erase.mpr ⟨hne,hQ⟩))
      have pos := card_pos.mpr ⟨x,mem_inter.mpr ⟨hxF,hxL⟩⟩
      omega
    _ = A.card := by simp

private theorem neighbor_bound {H : Family} (sub : H ⊆ Q) {L : Line} (hL : L ∈ H)
    (n : Nat) (degrees : ∀ x ∈ L, (star Q x).card ≤ n + 1) :
    (EFLCritical.neighbors H L).card ≤ L.card * n := by
  have incl : EFLCritical.neighbors H L ⊆ L.biUnion (fun x => (star Q x).erase L) := by
    intro M hM
    obtain ⟨hM,x,hx⟩ := mem_filter.mp hM
    obtain ⟨hxL,hxM⟩ := mem_inter.mp hx
    obtain ⟨hne,hH⟩ := mem_erase.mp hM
    exact mem_biUnion.mpr ⟨x,hxL,mem_erase.mpr ⟨hne,mem_filter.mpr ⟨sub hH,hxM⟩⟩⟩
  have e (x : Fin 13) (hx : x ∈ L) : ((star Q x).erase L).card ≤ n := by
    have hs : L ∈ star Q x := mem_filter.mpr ⟨sub hL,hx⟩
    rw [card_erase_of_mem hs]
    have := degrees x hx
    omega
  have b := (card_le_card incl).trans card_biUnion_le
  have hi := sum_le_sum e
  simpa [sum_const, nsmul_eq_mul] using b.trans hi

private theorem rank_erase {k : Nat} (cF : F.card = 5) (ne : k ≠ 5) :
    (atRank (Q.erase F) k).card = count Q k := by
  change _ = (Q.filter (fun L => L.card = k)).card
  congr 1
  ext L
  by_cases eq : L = F
  · subst L
    simp [atRank,cF,Ne.symm ne]
  · simp [atRank,eq]

/-- At tight capacity, five pairs and seven quads force at most five
triples into any 13-critical core. -/
theorem five_seven_quads_tight_colorable (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cover : Covers Q) (hF : F ∈ Q) (cF : F.card = 5)
    (bounds : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4)
    (budget : ∑ L ∈ Q.erase F, (L.card - 1) = 40)
    (p5 : count Q 2 = 5) (q7 : count Q 4 = 7) :
    EFL13Completion.Colorable Q := by
  let h : EFLLeeg15.Lineair Q := ⟨size,lin,cover⟩
  have meet := all_meet h hF cF budget
  let high := F.filter (fun x => 6 ≤ (star Q x).card)
  have split : Disjoint high (F \ high) := disjoint_sdiff
  have partition : high ∪ (F \ high) = F := union_sdiff_of_subset (filter_subset _ _)
  have totalP := row_sum lin hF meet 2
  have totalQ := row_sum lin hF meet 4
  rw [rank_erase cF (by decide), p5] at totalP
  rw [rank_erase cF (by decide), q7] at totalQ
  have psub (x : Fin 13) : row Q F x 2 ⊆ atRank Q 2 := by
    intro L hL
    obtain ⟨hs,cL⟩ := mem_filter.mp hL
    exact mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp hs).1).2,cL⟩
  have degree (x : Fin 13) : (star Q x).card ≤ 7 := by
    by_cases hx : x ∈ F
    · have b := anchor_degree h hF cF hx
      change 2 * ((star Q x).card - 1) ≤ 8 + (row Q F x 2).card at b
      have cp := card_le_card (psub x)
      change _ ≤ count Q 2 at cp
      omega
    · have := exterior_degree h cF meet hx
      omega
  have pmin (x : Fin 13) (hx : x ∈ high) : 2 ≤ (row Q F x 2).card := by
    obtain ⟨hxF,hx6⟩ := mem_filter.mp hx
    have b := anchor_degree h hF cF hxF
    change 2 * ((star Q x).card - 1) ≤ 8 + (row Q F x 2).card at b
    omega
  have high2 : high.card ≤ 2 := by
    have b := sum_le_sum pmin
    have capped : ∑ x ∈ high, (row Q F x 2).card ≤ ∑ x ∈ F, (row Q F x 2).card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    rw [sum_const, nsmul_eq_mul, Nat.cast_id] at b
    omega
  have high_budget (x : Fin 13) (hx : x ∈ high) :
      (row Q F x 3).card + (row Q F x 4).card ≤ 3 := by
    have r := row_eq h hF cF bounds (mem_filter.mp hx).1
    have := pmin x hx
    omega
  have low_budget (x : Fin 13) (hx : x ∈ F \ high) : (row Q F x 4).card ≤ 2 := by
    have r := row_eq h hF cF bounds (mem_sdiff.mp hx).1
    omega
  have high_triples : ∑ x ∈ high, (row Q F x 3).card ≤ 5 := by
    have a := sum_le_sum high_budget
    have b := sum_le_sum low_budget
    have cardlow := card_sdiff_of_subset (filter_subset (fun x => 6 ≤ (star Q x).card) F)
    change #(F \ high) = F.card - high.card at cardlow
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] at a
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, cardlow,cF] at b
    have e := sum_union split (f := fun x => (row Q F x 4).card)
    rw [partition,totalQ] at e
    omega
  suffices color : EFLCritical.Colorable Q 13 by
    obtain ⟨c,bound,proper⟩ := color
    refine ⟨fun L => ⟨c L.val,bound _ L.property⟩, ?_⟩
    intro L M ne meet eq
    obtain ⟨x,hx,hy⟩ := meet
    exact proper _ L.property _ M.property (fun e => ne (Subtype.ext e))
      ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩ (congrArg Fin.val eq)
  by_contra bad
  obtain ⟨H, sub, badH, _, critical⟩ := EFLCritical.critical_core Q bad
  have remain : H ⊆ insert F (atRank Q 4) ∪ high.biUnion (fun x => row Q F x 3) := by
    intro L hL
    by_cases leq : L = F
    · subst L
      exact mem_union_left _ (mem_insert_self _ _)
    have hQ : L ∈ Q.erase F := mem_erase.mpr ⟨leq,sub hL⟩
    obtain ⟨lo,hi⟩ := bounds L hQ
    have ncrit := critical L hL
    have n2 : L.card ≠ 2 := by
      intro c2
      have b := neighbor_bound sub hL 6 (fun x _ => degree x)
      omega
    by_cases c4 : L.card = 4
    · exact mem_union_left _ (mem_insert_of_mem (mem_filter.mpr ⟨sub hL,c4⟩))
    have c3 : L.card = 3 := by omega
    have exc : ∃ x ∈ L, 6 ≤ (star Q x).card := by
      by_contra hn
      push Not at hn
      have b := neighbor_bound sub hL 4 (fun x hx => Nat.le_of_lt_succ (hn x hx))
      omega
    obtain ⟨x,hx,hx6⟩ := exc
    have hxF : x ∈ F := by
      by_contra n
      have := exterior_degree h cF meet n
      omega
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨x,mem_filter.mpr ⟨hxF,hx6⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨hQ,hx⟩,c3⟩⟩)
  have big := EFLCritical.lt_card_of_bad H badH
  have large : (insert F (atRank Q 4)).card ≤ 8 := by
    have le := card_insert_le F (atRank Q 4)
    change _ ≤ count Q 4 + 1 at le
    omega
  have b := (card_le_card remain).trans (card_union_le (insert F (atRank Q 4))
    (high.biUnion (fun x => row Q F x 3)))
  have cap := card_biUnion_le (s := high) (t := fun x => row Q F x 3)
  omega

/-- The exact twenty-line profile with five pairs, seven triples,
seven quads and one five has a 13-colouring. -/
theorem m20_p5_t7_q7_f1_colorable (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cover : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (p5 : count Q 2 = 5) (t7 : count Q 3 = 7) (q7 : count Q 4 = 7) (f1 : count Q 5 = 1) :
    EFL13Completion.Colorable Q := by
  obtain ⟨F,hF⟩ := card_eq_one.mp f1
  have hf : F ∈ Q ∧ F.card = 5 := mem_filter.mp (hF ▸ mem_singleton_self F)
  have bounds (L : Line) (hL : L ∈ Q.erase F) : 2 ≤ L.card ∧ L.card ≤ 4 := by
    obtain ⟨ne,hQ⟩ := mem_erase.mp hL
    refine ⟨size L hQ, ?_⟩
    have hi := cap L hQ
    by_contra high
    have h5 : L ∈ Q.filter (fun L => L.card = 5) := mem_filter.mpr ⟨hQ,by omega⟩
    rw [hF,mem_singleton] at h5
    exact ne h5
  refine five_seven_quads_tight_colorable size lin cover hf.1 hf.2 bounds ?_ p5 q7
  rw [sum_rank bounds (fun k => k - 1), rank_erase hf.2 (by decide),
    rank_erase hf.2 (by decide), rank_erase hf.2 (by decide), p5,t7,q7]


end EFL13Geometry
