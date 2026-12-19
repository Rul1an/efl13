module
public import EFL13.M20.Telling
@[expose] public section

namespace EFLLeeg15
open Finset
variable {Q : Finset Line}

private def star (A : Finset Line) (x : P) (k : Nat) :=
  A.filter (fun L => x ∈ L ∧ L.card = k)

private theorem sum_rank {A : Finset Line} (hr : ∀ L ∈ A, 2 ≤ L.card ∧ L.card ≤ 4) :
    ∑ L ∈ A, (L.card - 1) =
      (A.filter (fun L => L.card = 2)).card +
      2 * (A.filter (fun L => L.card = 3)).card +
      3 * (A.filter (fun L => L.card = 4)).card := by
  have e : ∀ L ∈ A, L.card - 1 = (if L.card = 2 then 1 else 0) +
      (if L.card = 3 then 2 else 0) + (if L.card = 4 then 3 else 0) := by
    intro L hL
    obtain ⟨hl, hu⟩ := hr L hL
    interval_cases L.card <;> simp
  rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter,
    ← sum_filter, sum_const, sum_const, sum_const]
  simp [mul_comm]

private theorem incidence_sum {F : Line} {A : Finset Line} (k : Nat) :
    ∑ x ∈ F, (star A x k).card = ∑ L ∈ A.filter (fun L => L.card = k), (F ∩ L).card := by
  have e (x : P) : star A x k = (A.filter (fun L => L.card = k)).filter (fun L => x ∈ L) := by
    simp [star, filter_filter, and_comm]
  simp only [e, card_eq_sum_ones]
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro L _
  split_ifs with hk
  · rw [← sum_filter, filter_mem_eq_inter]
  · simp

private theorem card_star_bound {F : Line} {A : Finset Line}
    (hi : ∀ L ∈ A, (F ∩ L).card ≤ 1) (k : Nat) :
    ∑ x ∈ F, (star A x k).card ≤ (A.filter (fun L => L.card = k)).card := by
  rw [incidence_sum, card_eq_sum_ones]
  exact sum_le_sum (fun L hL => hi L (mem_filter.mp hL).1)

private theorem star_weight (h : Lineair Q) {F : Line} (hF : F ∈ Q) (cF : F.card = 5)
    (rank : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4) {x : P} (hx : x ∈ F) :
    (star (Q.erase F) x 2).card + 2 * (star (Q.erase F) x 3).card +
      3 * (star (Q.erase F) x 4).card = 8 := by
  let A := (Q.erase F).filter (fun L => x ∈ L)
  have he : insert F A = Q.filter (fun L => x ∈ L) := by
    ext L
    by_cases hLF : L = F
    · subst L
      simp [hF, hx]
    · simp [A, hLF, and_comm]
  have hw := graadL h x
  rw [← he, sum_insert (by simp [A]), cF] at hw
  have hf (k : Nat) : A.filter (fun L => L.card = k) = star (Q.erase F) x k := by
    simp [A, star, filter_filter]
  rw [sum_rank (fun L hL => rank L (mem_filter.mp hL).1), hf, hf, hf] at hw
  omega

private theorem totals (h : Lineair Q) {F : Line} (hF : F ∈ Q) (cF : F.card = 5)
    (rank : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4)
    (h2 : ((Q.erase F).filter (fun L => L.card = 2)).card = 2)
    (h3 : ((Q.erase F).filter (fun L => L.card = 3)).card = 12)
    (h4 : ((Q.erase F).filter (fun L => L.card = 4)).card = 5) :
    (∑ x ∈ F, (star (Q.erase F) x 2).card) = 1 ∧
      (∑ x ∈ F, (star (Q.erase F) x 4).card) = 5 := by
  have hi (L) (hL : L ∈ Q.erase F) :=
    h.linear F hF L (mem_erase.mp hL).2 (Ne.symm (mem_erase.mp hL).1)
  have b2 := card_star_bound hi 2
  have b3 := card_star_bound hi 3
  have b4 := card_star_bound hi 4
  rw [h2] at b2
  rw [h3] at b3
  rw [h4] at b4
  have w : ∑ x ∈ F, ((star (Q.erase F) x 2).card + 2 * (star (Q.erase F) x 3).card +
      3 * (star (Q.erase F) x 4).card) = ∑ _x ∈ F, 8 :=
    sum_congr rfl (fun _ hx => star_weight h hF cF rank hx)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, cF] at w
  simp only [nsmul_eq_mul] at w
  omega

private theorem anchors (h : Lineair Q) {F : Line} (hF : F ∈ Q) (cF : F.card = 5)
    (rank : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4)
    (s2 : (∑ x ∈ F, (star (Q.erase F) x 2).card) = 1)
    (s4 : (∑ x ∈ F, (star (Q.erase F) x 4).card) = 5) :
    ∃ a b c : P, a ∈ F ∧ b ∈ F ∧ c ∈ F ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (star (Q.erase F) a 3).card = 1 ∧ (star (Q.erase F) c 3).card = 1 ∧
      (star (Q.erase F) b 4).card = 1 ∧ (star (Q.erase F) b 2).card = 1 ∧
      (∀ y ∈ F, (star (Q.erase F) y 2).card = 1 → y = b) := by
  let p := fun x => (star (Q.erase F) x 2).card
  let q := fun x => (star (Q.erase F) x 4).card
  have bound (x) (hx : x ∈ F) : p x ≤ 1 := by
    have := single_le_sum (f := p) (fun _ _ => Nat.zero_le _) hx
    exact this.trans (Nat.le_of_eq s2)
  have hp (x) (hx : x ∈ F) : p x = if p x = 1 then 1 else 0 := by
    have := bound x hx
    split <;> omega
  have cs : (F.filter (fun x => p x = 1)).card = 1 := by
    calc
      _ = ∑ x ∈ F, p x := by rw [sum_congr rfl hp, ← sum_filter]; simp
      _ = 1 := s2
  obtain ⟨b, hb⟩ := card_eq_one.mp cs
  have hb' : b ∈ F ∧ p b = 1 := mem_filter.mp (hb ▸ mem_singleton_self b)
  have only (y) (hy : y ∈ F) (hy' : p y = 1) : y = b := by
    have hy'' : y ∈ F.filter (fun x => p x = 1) := mem_filter.mpr ⟨hy, hy'⟩
    rwa [hb, mem_singleton] at hy''
  have hqb : q b = 1 := by
    have := star_weight h hF cF rank hb'.1
    change p b + 2 * _ + 3 * q b = 8 at this
    omega
  have hq (x) (hx : x ∈ F) : q x = p x + (if q x = 2 then 2 else 0) := by
    have := star_weight h hF cF rank hx
    have _hb := bound x hx
    change p x + 2 * _ + 3 * q x = 8 at this
    split <;> omega
  have cq : (F.filter (fun x => q x = 2)).card = 2 := by
    have e : ∑ x ∈ F, q x = (∑ x ∈ F, p x) + (F.filter (fun x => q x = 2)).card * 2 := by
      rw [sum_congr rfl hq, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id]
    change ∑ x ∈ F, q x = 5 at s4
    change ∑ x ∈ F, p x = 1 at s2
    omega
  obtain ⟨a, c, hac, he⟩ := card_eq_two.mp cq
  have ha : a ∈ F ∧ q a = 2 := mem_filter.mp (he ▸ mem_insert_self a {c})
  have hc : c ∈ F ∧ q c = 2 := mem_filter.mp (he ▸ mem_insert_of_mem (mem_singleton_self c))
  have triple (x) (hx : x ∈ F) (hx' : q x = 2) : (star (Q.erase F) x 3).card = 1 := by
    have hw := star_weight h hF cF rank hx
    change p x + 2 * (star (Q.erase F) x 3).card + 3 * q x = 8 at hw
    have := bound x hx
    omega
  exact ⟨a, b, c, ha.1, hb'.1, hc.1, by intro e; exact (by omega : q a ≠ q b) (congrArg q e), hac,
    by intro e; exact (by omega : q b ≠ q c) (congrArg q e),
    triple a ha.1 ha.2, triple c hc.1 hc.2, hqb, hb'.2, only⟩

private theorem obstruction (h : Lineair Q) {F : Line} (hF : F ∈ Q) (cF : F.card = 5)
    (rank : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4)
    {a b c : P} (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ta : (star (Q.erase F) a 3).card = 1) (tc : (star (Q.erase F) c 3).card = 1)
    (qb : (star (Q.erase F) b 4).card = 1)
    (pb : ∀ y ∈ F, (star (Q.erase F) y 2).card = 1 → y = b)
    (s2 : (∑ x ∈ F, (star (Q.erase F) x 2).card) = 1) : False := by
  obtain ⟨A, hA⟩ := card_eq_one.mp ta
  obtain ⟨C, hC⟩ := card_eq_one.mp tc
  obtain ⟨M, hM⟩ := card_eq_one.mp qb
  have data {x k L} (hL : L ∈ star (Q.erase F) x k) :
      L ≠ F ∧ L ∈ Q ∧ x ∈ L ∧ L.card = k := by
    simpa [star, and_assoc] using hL
  have hm := data (hM ▸ mem_singleton_self M)
  have hA' := data (hA ▸ mem_singleton_self A)
  have hC' := data (hC ▸ mem_singleton_self C)
  have hMF : M ∩ F = {b} := by
    symm
    apply eq_of_subset_of_card_le
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hm.2.2.1, hb⟩)
    · simpa using h.linear M hm.2.1 F hF hm.1
  have hd : (M \ F).card = 3 := by
    have e := card_sdiff_add_card_inter M F
    rw [hMF, hm.2.2.2] at e
    simpa using e
  have covered : M \ F ⊆ (M ∩ A) ∪ (M ∩ C) := by
    intro x hx
    obtain ⟨hxM, hxF⟩ := mem_sdiff.mp hx
    have existsLine (y : P) : y ∈ F → ∃ L, L ∈ Q ∧ y ∈ L ∧ x ∈ L := by
      intro hy
      exact h.cover y x (fun he => hxF (he ▸ hy))
    classical
    let l (y : P) := if hy : y ∈ F then (existsLine y hy).choose else F
    have dl (y : P) (hy : y ∈ F) : l y ∈ Q ∧ y ∈ l y ∧ x ∈ l y := by
      simpa only [l, dite_eq_left hy] using (existsLine y hy).choose_spec
    have neF (y : P) (hy : y ∈ F) : l y ≠ F := fun he => hxF (he ▸ (dl y hy).2.2)
    have lb : l b = M :=
      uniekL h (dl b hb).1 hm.2.1 (fun e : b = x => hxF (e ▸ hb))
        (dl b hb).2.1 (dl b hb).2.2 hm.2.2.1 hxM
    have injective : Set.InjOn l ↑F := by
      intro y hy z hz hyz
      by_contra hn
      have e := uniekL h (dl y hy).1 hF hn (dl y hy).2.1 (hyz ▸ (dl z hz).2.1) hy hz
      exact neF y hy e
    have sizes (y : P) (hy : y ∈ F) : 3 ≤ (l y).card ∧ (l y).card ≤ 4 := by
      have hr := rank _ (mem_erase.mpr ⟨neF y hy, (dl y hy).1⟩)
      refine ⟨?_, hr.2⟩
      by_contra hn
      have h2 : (l y).card = 2 := by omega
      have mem : l y ∈ star (Q.erase F) y 2 := by
        simp [star, neF y hy, (dl y hy).1, (dl y hy).2.1, h2]
      have hpos := card_pos.mpr ⟨l y, mem⟩
      have hle := single_le_sum (f := fun z => (star (Q.erase F) z 2).card)
        (fun _ _ => Nat.zero_le _) hy
      rw [s2] at hle
      have eq := pb y hy (by omega)
      subst y
      rw [lb, hm.2.2.2] at h2
      contradiction
    have either : (l a).card = 3 ∨ (l c).card = 3 := by
      by_contra hn
      have hra := sizes a ha
      have hrc := sizes c hc
      push Not at hn
      have h43 : ∀ y ∈ ({a,b,c} : Finset P), (l y).card = 4 := by
        intro y hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · omega
        · rw [lb, hm.2.2.2]
        · omega
      have hsub : ({a,b,c} : Finset P) ⊆ F := by
        simp [insert_subset_iff, ha, hb, hc]
      have lower : (∑ y ∈ F, (2 + if y ∈ ({a,b,c} : Finset P) then 1 else 0)) ≤
          ∑ y ∈ F, ((l y).card - 1) := by
        refine sum_le_sum (fun y hy => ?_)
        split_ifs with hs
        · have := h43 y hs
          omega
        · have := sizes y hy
          omega
      have card3 : ({a,b,c} : Finset P).card = 3 := by
        simp [card_insert_of_notMem, hab, hac, hbc]
      rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter,
        inter_eq_right.mpr hsub, sum_const, sum_const, cF, card3] at lower
      have upper : (∑ y ∈ F, ((l y).card - 1)) ≤ 12 := by
        have e := sum_image (f := fun z : Line => z.card - 1) injective
        rw [← e, ← graadL h x]
        apply sum_le_sum_of_subset_of_nonneg
        · intro L hL
          obtain ⟨y, hy, rfl⟩ := mem_image.mp hL
          exact mem_filter.mpr ⟨(dl y hy).1, (dl y hy).2.2⟩
        · exact fun _ _ _ => Nat.zero_le _
      norm_num [nsmul_eq_mul] at lower
      omega
    have same {y : P} (hy : y ∈ F) (he : (l y).card = 3) {T : Line}
        (hT : star (Q.erase F) y 3 = {T}) : x ∈ T := by
      have hm' : l y ∈ star (Q.erase F) y 3 := by
        simp [star, neF y hy, (dl y hy).1, (dl y hy).2.1, he]
      rw [hT, mem_singleton] at hm'
      exact hm' ▸ (dl y hy).2.2
    exact mem_union.mpr (either.imp
      (fun he => mem_inter.mpr ⟨hxM, same ha he hA⟩)
      (fun he => mem_inter.mpr ⟨hxM, same hc he hC⟩))
  have bA := h.linear M hm.2.1 A hA'.2.1 (fun he => by simp [← he, hm.2.2.2] at hA')
  have bC := h.linear M hm.2.1 C hC'.2.1 (fun he => by simp [← he, hm.2.2.2] at hC')
  have bound := (card_le_card covered).trans (card_union_le (M ∩ A) (M ∩ C))
  omega

/-- Structural replacement for the m=20 catalogue proof. -/
theorem profiel_m20_t12_q5_f1_structuur {Q : Finset Line} (h : Lineair Q)
    (le5 : ∀ L ∈ Q, L.card ≤ 5)
    (h5 : (Q.filter (fun L => L.card = 5)).card = 1)
    (h4 : (Q.filter (fun L => L.card = 4)).card = 5)
    (hm : Q.card = 20 ∨ (Q.filter (fun L => L.card = 3)).card = 12) : False := by
  have h2 := twee_paren h le5 h5 h4 hm
  obtain ⟨F, hF⟩ := card_eq_one.mp h5
  have hf : F ∈ Q ∧ F.card = 5 := mem_filter.mp (hF ▸ mem_singleton_self F)
  have rem (k : Nat) (hk : k ≠ 5) :
      (Q.erase F).filter (fun L => L.card = k) = Q.filter (fun L => L.card = k) := by
    ext L
    by_cases hLF : L = F
    · subst L
      simp [hf.2, Ne.symm hk]
    · simp [hLF]
  have rank (L : Line) (hL : L ∈ Q.erase F) : 2 ≤ L.card ∧ L.card ≤ 4 := by
    obtain ⟨hn, hL⟩ := mem_erase.mp hL
    have hc := le5 L hL
    refine ⟨h.size L hL, ?_⟩
    by_contra hb
    have hm' : L ∈ Q.filter (fun L => L.card = 5) := mem_filter.mpr ⟨hL, by omega⟩
    rw [hF, mem_singleton] at hm'
    exact hn hm'
  have ct : (Q.filter (fun L => L.card = 3)).card = 12 := by
    rcases hm with hm | hm
    · have e : Q.card = (Q.filter (fun L => L.card = 2)).card +
          (Q.filter (fun L => L.card = 3)).card + (Q.filter (fun L => L.card = 4)).card +
          (Q.filter (fun L => L.card = 5)).card := by
        have key (L : Line) (hL : L ∈ Q) :
            (1 : Nat) = (if L.card = 2 then 1 else 0) + (if L.card = 3 then 1 else 0) +
              (if L.card = 4 then 1 else 0) + (if L.card = 5 then 1 else 0) := by
          have hlo := h.size L hL
          have hhi := le5 L hL
          interval_cases L.card <;> simp
        conv_lhs => rw [card_eq_sum_ones, sum_congr rfl key]
        simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
      omega
    · exact hm
  obtain ⟨s2, s4⟩ := totals h hf.1 hf.2 rank
    (by rwa [rem 2 (by decide)]) (by rwa [rem 3 (by decide)]) (by rwa [rem 4 (by decide)])
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc, ta, tc, qb, _, pb⟩ :=
    anchors h hf.1 hf.2 rank s2 s4
  exact obstruction h hf.1 hf.2 rank ha hb hc hab hac hbc ta tc qb pb s2


end EFLLeeg15
