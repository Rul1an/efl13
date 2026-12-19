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

private theorem small_neighbors {H : Family} (sub : H ⊆ Q) {L : Line} (hL : L ∈ H)
    (size : L.card ≤ 3) (degrees : ∀ x ∈ L, (star Q x).card ≤ 5) :
    (EFLCritical.neighbors H L).card ≤ 12 := by
  have incl : EFLCritical.neighbors H L ⊆ L.biUnion (fun x => (star Q x).erase L) := by
    intro M hM
    obtain ⟨hM,x,hx⟩ := mem_filter.mp hM
    obtain ⟨hxL,hxM⟩ := mem_inter.mp hx
    obtain ⟨hne,hH⟩ := mem_erase.mp hM
    exact mem_biUnion.mpr ⟨x,hxL,mem_erase.mpr ⟨hne,mem_filter.mpr ⟨sub hH,hxM⟩⟩⟩
  have e (x : Fin 13) (hx : x ∈ L) : ((star Q x).erase L).card ≤ 4 := by
    have hs : L ∈ star Q x := mem_filter.mpr ⟨sub hL,hx⟩
    rw [card_erase_of_mem hs]
    have := degrees x hx
    omega
  have b := (card_le_card incl).trans card_biUnion_le
  have hi := sum_le_sum e
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at hi
  omega

/-- At tight five-line capacity, two pair lines permit at most one
point of degree six. Seven large lines then leave room for no
13-critical core. -/
theorem five_tight_capacity_colorable (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cover : Covers Q) (hF : F ∈ Q) (cF : F.card = 5)
    (budget : ∑ L ∈ Q.erase F, (L.card - 1) = 40)
    (p2 : count Q 2 = 2) (large : (Q.filter (fun L => 4 ≤ L.card)).card ≤ 7) :
    EFL13Completion.Colorable Q := by
  let h : EFLLeeg15.Lineair Q := ⟨size,lin,cover⟩
  let pairs := Q.filter (fun L => L.card = 2)
  have pairs2 : pairs.card = 2 := p2
  obtain ⟨P,hP⟩ := card_pos.mp (show 0 < pairs.card by rw [pairs2]; decide)
  obtain ⟨hPQ,cP⟩ := mem_filter.mp hP
  have pne : P ≠ F := fun he => by rw [he,cF] at cP; contradiction
  have meet := all_meet h hF cF budget
  obtain ⟨e,heP,heF⟩ := not_disjoint_iff.mp (meet P (mem_erase.mpr ⟨pne,hPQ⟩))
  have only (x : Fin 13) (hx : x ∈ F) (hxP : x ∈ P) : x = e := by
    have he := EFLLeeg15.uniekL h hPQ hF
      (x := x) (y := e)
    by_contra hn
    exact pne (he hn hxP heP hx heF)
  have psub (x : Fin 13) : (star (Q.erase F) x).filter (fun L => L.card = 2) ⊆ pairs := by
    intro L hL
    obtain ⟨hs,cL⟩ := mem_filter.mp hL
    exact mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp hs).1).2,cL⟩
  have all_deg (x : Fin 13) (ne : x ≠ e) : (star Q x).card ≤ 5 := by
    by_cases hx : x ∈ F
    · have b := anchor_degree h hF cF hx
      have inc : (star (Q.erase F) x).filter (fun L => L.card = 2) ⊆ pairs.erase P := by
        intro L hL
        have neq : L ≠ P := fun he => ne (only x hx (he ▸ (mem_filter.mp (mem_filter.mp hL).1).2))
        exact mem_erase.mpr ⟨neq,psub x hL⟩
      have cp := card_le_card inc
      rw [card_erase_of_mem hP,pairs2] at cp
      omega
    · exact exterior_degree h cF meet hx
  have deg_e : (star Q e).card ≤ 6 := by
    have b := anchor_degree h hF cF heF
    have cp := card_le_card (psub e)
    rw [pairs2] at cp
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
  have remains : H ⊆ (Q.filter (fun L => 4 ≤ L.card)) ∪ star Q e := by
    intro L hL
    by_cases h4 : 4 ≤ L.card
    · exact mem_union_left _ (mem_filter.mpr ⟨sub hL,h4⟩)
    · apply mem_union_right _
      apply mem_filter.mpr
      refine ⟨sub hL, ?_⟩
      by_contra hn
      have low := small_neighbors sub hL (by omega) (fun x hx => all_deg x (fun he => hn (he ▸ hx)))
      have high := critical L hL
      omega
  have b := (card_le_card remains).trans
    (card_union_le (Q.filter (fun L => 4 ≤ L.card)) (star Q e))
  have small := b.trans (Nat.add_le_add large deg_e)
  exact (not_lt_of_ge small) (EFLCritical.lt_card_of_bad H badH)

/-- The exact nineteen-line profile with two pairs, ten triples,
six quads and one five has a 13-colouring. -/
theorem m19_p2_t10_q6_f1_colorable (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cover : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (p2 : count Q 2 = 2) (t10 : count Q 3 = 10) (q6 : count Q 4 = 6) (f1 : count Q 5 = 1) :
    EFL13Completion.Colorable Q := by
  obtain ⟨F,hF⟩ := card_eq_one.mp f1
  have hf : F ∈ Q ∧ F.card = 5 := mem_filter.mp (hF ▸ mem_singleton_self F)
  have rem (k : Nat) (ne : k ≠ 5) :
      ((Q.erase F).filter (fun L => L.card = k)).card = count Q k := by
    change _ = (Q.filter (fun L => L.card = k)).card
    congr 1
    ext L
    by_cases eq : L = F
    · subst L
      simp [hf.2,Ne.symm ne]
    · simp [eq]
  have weight (L : Line) (hL : L ∈ Q.erase F) : L.card - 1 =
      (if L.card = 2 then 1 else 0) + (if L.card = 3 then 2 else 0) + (if L.card = 4 then 3 else 0) := by
    obtain ⟨ne,hQ⟩ := mem_erase.mp hL
    have lo := size L hQ
    have hi := cap L hQ
    have nf : L.card ≠ 5 := by
      intro cL
      have mem : L ∈ Q.filter (fun L => L.card = 5) := mem_filter.mpr ⟨hQ,cL⟩
      rw [hF,mem_singleton] at mem
      exact ne mem
    interval_cases L.card <;> simp_all
  refine five_tight_capacity_colorable size lin cover hf.1 hf.2 ?_ p2 ?_
  · rw [sum_congr rfl weight, sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter,
      ← sum_filter, sum_const, sum_const, sum_const]
    simp only [nsmul_eq_mul, Nat.cast_id, mul_one]
    rw [rem 2 (by decide), rem 3 (by decide), rem 4 (by decide), p2,t10,q6]
    decide
  · have sub : (Q.filter (fun L => 4 ≤ L.card)) ⊆
        (Q.filter (fun L => L.card = 4)) ∪ (Q.filter (fun L => L.card = 5)) := by
      intro L hL
      obtain ⟨hQ,lo⟩ := mem_filter.mp hL
      have hi := cap L hQ
      exact mem_union.mpr ((show L.card = 4 ∨ L.card = 5 by omega).imp
        (fun e => mem_filter.mpr ⟨hQ,e⟩) (fun e => mem_filter.mpr ⟨hQ,e⟩))
    have b := (card_le_card sub).trans
      (card_union_le (Q.filter (fun L => L.card = 4)) (Q.filter (fun L => L.card = 5)))
    change _ ≤ count Q 4 + count Q 5 at b
    omega


end EFL13Geometry
