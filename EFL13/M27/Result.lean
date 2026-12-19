module
public import EFL13.M27.Matching
public import EFL13.M27.Pairs
public import EFL13.BuitenGewicht24
public import Mathlib.Combinatorics.Hall.Finite
@[expose] public section

namespace EFLM27Structural
open Finset EFL13Geometry EFLThreeFivesM25
variable {Q : Family}

private def triples (Q : Family) : Family := Q.filter (·.card = 3)
private def quads (Q : Family) : Family := Q.filter (·.card = 4)
private def bulk (Q : Family) : Family := Q.filter (3 ≤ ·.card)

private theorem local_sum (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 4) (x : Fin 13) :
    deg (pairs Q) x + 2 * deg (bulk Q) x + deg (quads Q) x = 12 := by
  have byRank := EFLLeeg15.graadL g x
  change (∑ L ∈ incident Q x, (L.card - 1)) = 12 at byRank
  rw [m24_sum_rank (A := incident Q x) (fun L hL => ⟨g.size L (mem_filter.mp hL).1,cap L (mem_filter.mp hL).1⟩) (· - 1)] at byRank
  have form (k : ℕ) : (m24_atRank (incident Q x) k).card = deg (Q.filter (·.card = k)) x := by
    simp [deg,incident,m24_atRank,filter_filter,and_comm]
  rw [form,form,form] at byRank
  let T := triples Q
  let U := quads Q
  have split : incident (bulk Q) x = incident T x ∪ incident U x := by
    ext L
    simp only [bulk,T,U,triples,quads,incident,mem_filter,mem_union]
    constructor
    · rintro ⟨⟨lQ,low⟩,hx⟩
      have hi := cap L lQ
      by_cases c : L.card = 3
      · exact Or.inl ⟨⟨lQ,c⟩,hx⟩
      · exact Or.inr ⟨⟨lQ,by omega⟩,hx⟩
    · rintro (⟨⟨lQ,c⟩,hx⟩ | ⟨⟨lQ,c⟩,hx⟩) <;> exact ⟨⟨lQ,by omega⟩,hx⟩
  have dis : Disjoint (incident T x) (incident U x) := by
    apply disjoint_left.mpr
    intro L l m
    have lt := (mem_filter.mp (mem_filter.mp l).1).2
    have lm := (mem_filter.mp (mem_filter.mp m).1).2
    omega
  have eq : deg (bulk Q) x = deg T x + deg U x := by
    change (incident (bulk Q) x).card = _
    rw [split,card_union_of_disjoint dis]
    rfl
  change deg (pairs Q) x * (2-1) + deg T x * (3-1) + deg U x * (4-1) = 12 at byRank
  rw [eq]
  change deg (pairs Q) x + 2 * (deg T x + deg U x) + deg U x = 12
  omega

private theorem color_with_partition (k : ℕ) (u : k + count Q 4 ≤ 13)
    (t : EFLCritical.Colorable (triples Q) k)
    (cap : ∀ L ∈ Q, L.card ≤ 4) :
    ∃ c : Line → Fin 13, (∀ L ∈ bulk Q, ∀ M ∈ bulk Q, L ≠ M →
          (L ∩ M).Nonempty → c L ≠ c M) ∧
      (∀ L ∈ triples Q, (c L).val < k) ∧ (∀ L ∈ quads Q, k ≤ (c L).val) ∧
      (∀ L ∈ quads Q, ∀ M ∈ quads Q, c L = c M → L = M) := by
  obtain ⟨col,colBd,colProper⟩ := t
  let e := Fintype.equivFin ↥(quads Q)
  have f (i : ↥(quads Q)) : k + (e i).val < 13 := by
    have : (e i).val < (quads Q).card := (e i).isLt.trans_le (Fintype.card_coe _).le
    change k + (quads Q).card ≤ 13 at u
    omega
  have k13 : k ≤ 13 := by omega
  let c (L : Line) : Fin 13 := if ht : L ∈ triples Q then ⟨col L,colBd L ht |>.trans_le k13⟩
      else if hu : L ∈ quads Q then ⟨k+(e ⟨L,hu⟩).val, f ⟨L,hu⟩⟩ else 0
  have e3 {L : Line} (h : L ∈ triples Q) : (c L).val = col L := by simp [c,h]
  have e4 {L : Line} (h : L ∈ quads Q) : (c L).val = k + (e ⟨L,h⟩).val := by
    have no : L ∉ triples Q := by
      intro ht
      have a := (mem_filter.mp ht).2
      have b := (mem_filter.mp h).2
      omega
    simp [c,no,h]
  have small : ∀ L ∈ triples Q, (c L).val < k := fun L h => by rw [e3 h]; exact colBd L h
  have large : ∀ L ∈ quads Q, k ≤ (c L).val := fun L h => by rw [e4 h]; omega
  have sep (L : Line) (hl : L ∈ quads Q) (M : Line) (hm : M ∈ quads Q) (eq : c L = c M) : L = M := by
    have he := congrArg Fin.val eq
    rw [e4 hl,e4 hm] at he
    have ee : e ⟨L,hl⟩ = e ⟨M,hm⟩ := Fin.ext (by omega)
    exact congrArg Subtype.val (e.injective ee)
  refine ⟨c,?_,small,large,sep⟩
  have cl (L : Line) (hL : L ∈ bulk Q) : L ∈ triples Q ∨ L ∈ quads Q := by
    obtain ⟨hr,lo⟩ := mem_filter.mp hL
    have hi := cap L hr
    by_cases h : L.card = 3
    · exact Or.inl (mem_filter.mpr ⟨hr,h⟩)
    · exact Or.inr (mem_filter.mpr ⟨hr,by omega⟩)
  intro L l M m ne hit eq
  have ev := congrArg Fin.val eq
  rcases cl L l with tL | qL <;> rcases cl M m with tM | qM
  · rw [e3 tL,e3 tM] at ev
    exact colProper _ tL _ tM ne hit ev
  · have := small _ tL
    have := large _ qM
    omega
  · have := large _ qL
    have := small _ tM
    omega
  · exact ne (sep L qL M qM eq)

private theorem star_case (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 4)
    {x : Fin 13} (xd : deg (pairs Q) x = 6) (sx : incident (pairs Q) x = pairs Q)
    (k : ℕ) (c : Line → Fin 13) (proper : ∀ L ∈ bulk Q, ∀ M ∈ bulk Q, L ≠ M →
      (L ∩ M).Nonempty → c L ≠ c M)
    (small : ∀ L ∈ triples Q, (c L).val < k) (large : ∀ L ∈ quads Q, k ≤ (c L).val)
    (sep : ∀ L ∈ quads Q, ∀ M ∈ quads Q, c L = c M → L = M) : EFL13Completion.Colorable Q := by
  classical
  let P := pairs Q
  let X := bulk Q
  let N := around P x
  have pc P' (hp : P' ∈ P) : P'.card = 2 := (mem_filter.mp hp).2
  have ns : N.card = 6 := (card_around pc x).trans xd
  have point {y : Fin 13} (hy : y ∈ N) : y ≠ x ∧ ({x,y} : Line) ∈ P := by
    simpa [N,around] using hy
  have hub_mem (L : Line) (hl : L ∈ P) : x ∈ L := by
    have mem : L ∈ incident (pairs Q) x := by rw [sx]; exact hl
    exact (mem_filter.mp mem).2
  have leaf_degree (y : ↥N) : deg P y.val = 1 := by
    obtain ⟨ne,py⟩ := point y.property
    have eq : incident P y.val = {{x,y.val}} := by
      ext L
      simp only [incident,mem_filter,mem_singleton]
      constructor
      · rintro ⟨hp,hy⟩
        exact EFLLeeg15.eq_pair_of_card (pc L hp) ne.symm (hub_mem L hp) hy
      · rintro rfl
        exact ⟨py,by simp⟩
    simp [deg,eq]
  have leaf (y : ↥N) : deg X y.val ≤ 5 ∧ 1 ≤ deg (quads Q) y.val := by
    have loc := local_sum g cap y.val
    have d := leaf_degree y
    change deg P y.val + 2 * deg X y.val + deg (quads Q) y.val = 12 at loc
    omega
  have hub : deg X x ≤ 3 := by
    have loc := local_sum g cap x
    change deg (pairs Q) x + 2 * deg X x + deg (quads Q) x = 12 at loc
    omega
  let seen (y : ↥N) := ((incident X x) ∪ (incident X y.val)).image c
  let allowed (y : ↥N) : Finset (Fin 13) := univ \ seen y
  have allows (y : ↥N) : 5 ≤ (allowed y).card := by
    have upper := (card_image_le (s := incident X x ∪ incident X y.val) (f := c)).trans
      (card_union_le _ _)
    change (seen y).card ≤ deg X x + deg X y.val at upper
    have := (leaf y).1
    rw [show (allowed y).card = 13 - (seen y).card by
      simp [allowed,card_sdiff_of_subset (subset_univ (seen y))]]
    omega
  have total : 6 ≤ ((univ : Finset ↥N).biUnion allowed).card := by
    obtain ⟨y0,hy0⟩ := card_pos.mp (by omega : 0 < N.card)
    let y : ↥N := ⟨y0,hy0⟩
    by_cases hx : 0 < deg (quads Q) x
    · have hsmall : deg X x ≤ 2 := by
        have loc := local_sum g cap x
        change deg (pairs Q) x + 2 * deg X x + deg (quads Q) x = 12 at loc
        omega
      have upper := (card_image_le (s := incident X x ∪ incident X y.val) (f := c)).trans
        (card_union_le _ _)
      change (seen y).card ≤ deg X x + deg X y.val at upper
      have a := (leaf y).1
      have b := card_le_card (show allowed y ⊆ (univ : Finset ↥N).biUnion allowed from
        fun i hi => mem_biUnion.mpr ⟨y,mem_univ _,hi⟩)
      change (univ \ seen y).card ≤ _ at b
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at b
      omega
    · obtain ⟨L,hL⟩ := card_pos.mp (show 0 < (incident (quads Q) y.val).card from (leaf y).2)
      obtain ⟨qL,yL⟩ := mem_filter.mp hL
      have L4 := (mem_filter.mp qL).2
      obtain ⟨z0,hz0,nL⟩ : ∃ z ∈ N, z ∉ L := by
        by_contra! no
        have r := card_le_card (show N ⊆ L from no)
        omega
      let z : ↥N := ⟨z0,hz0⟩
      have xL : x ∉ L := by
        intro h
        exact hx (card_pos.mpr ⟨L,mem_filter.mpr ⟨qL,h⟩⟩)
      have inSeen : c L ∈ seen y := mem_image.mpr ⟨L,mem_union_right _
        (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp qL).1,by omega⟩,yL⟩),rfl⟩
      have nz : c L ∈ allowed z := by
        apply mem_sdiff.mpr
        refine ⟨mem_univ _,?_⟩
        intro h
        obtain ⟨M,hm,eq⟩ := mem_image.mp h
        have hMB : M ∈ X := (mem_union.mp hm).elim (fun h => (mem_filter.mp h).1)
          (fun h => (mem_filter.mp h).1)
        obtain ⟨mQ,mlo⟩ := mem_filter.mp hMB
        have hi := cap M mQ
        have m4 : M.card = 4 := by
          by_contra! no
          have mt : M ∈ triples Q := mem_filter.mpr ⟨mQ,by omega⟩
          have a := small M mt
          have b := large L qL
          have e := congrArg Fin.val eq
          omega
        have same := sep M (mem_filter.mpr ⟨mQ,m4⟩) L qL eq
        subst M
        exact (mem_union.mp hm).elim (fun h => xL (mem_filter.mp h).2)
          (fun h => nL (mem_filter.mp h).2)
      have clear : c L ∉ allowed y := fun h => (mem_sdiff.mp h).2 inSeen
      have b := card_le_card (show insert (c L) (allowed y) ⊆ (univ : Finset ↥N).biUnion allowed from by
        intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · exact mem_biUnion.mpr ⟨z,mem_univ _,nz⟩
        · exact mem_biUnion.mpr ⟨y,mem_univ _,hi⟩)
      rw [card_insert_of_notMem clear] at b
      have := allows y
      omega
  have hall (Y : Finset ↥N) : Y.card ≤ (Y.biUnion allowed).card := by
    have ny : Fintype.card ↥N = 6 := (Fintype.card_coe N).trans ns
    by_cases big : 6 ≤ Y.card
    · have hY : Y.card ≤ (univ : Finset ↥N).card := card_le_univ Y
      rw [card_univ,ny] at hY
      have eq : Y = univ := eq_of_subset_of_card_le (subset_univ Y) (by rw [card_univ,ny]; exact big)
      rw [eq,card_univ,ny]
      exact total
    · rcases Y.eq_empty_or_nonempty with rfl | ⟨y,my⟩
      · simp
      have b := card_le_card (show allowed y ⊆ Y.biUnion allowed from
        fun i hi => mem_biUnion.mpr ⟨y,my,hi⟩)
      have a := allows y
      omega
  obtain ⟨d,inj,cols⟩ := (all_card_le_biUnion_card_iff_existsInjective' allowed).mp hall
  have repr (L : Line) (hl : L ∈ P) : ∃ y : ↥N, L = {x,y.val} := by
    have hxL := hub_mem L hl
    have pcL := pc L hl
    obtain ⟨y,yEq⟩ := card_eq_one.mp (show (L.erase x).card = 1 by rw [card_erase_of_mem hxL,pcL])
    have ym : y ∈ L.erase x := yEq ▸ mem_singleton_self _
    have neq := ne_of_mem_erase ym
    have shape : L = {x,y} := by rw [← insert_erase hxL,yEq]
    exact ⟨⟨y,by simp [N,around,neq,← shape,hl]⟩,shape⟩
  let coloring (L : Line) : Fin 13 := if hp : L ∈ P then d (repr L hp).choose else c L
  have mixed (L M : Line) (lp : L ∈ P) (mb : M ∈ X) (hit : (L ∩ M).Nonempty) :
      d (repr L lp).choose ≠ c M := by
    have shape := (repr L lp).choose_spec
    let y : ↥N := (repr L lp).choose
    have free := (mem_sdiff.mp (cols y)).2
    intro eq
    apply free
    obtain ⟨i,hi⟩ := hit
    obtain ⟨il,im⟩ := mem_inter.mp hi
    rw [shape] at il
    apply mem_image.mpr
    refine ⟨M,?_,eq.symm⟩
    rcases mem_insert.mp il with rfl | il
    · exact mem_union_left _ (mem_filter.mpr ⟨mb,im⟩)
    · obtain rfl := mem_singleton.mp il
      exact mem_union_right _ (mem_filter.mpr ⟨mb,im⟩)
  have bulk_of_not {L : Line} (hL : L ∈ Q) (hp : L ∉ P) : L ∈ X := by
    have lo := g.size L hL
    have neq : L.card ≠ 2 := fun e => hp (mem_filter.mpr ⟨hL,e⟩)
    exact mem_filter.mpr ⟨hL,by omega⟩
  apply EFLM26OneQuad.to_completion
  refine ⟨fun L => (coloring L).val,fun L _ => (coloring L).isLt,?_⟩
  intro L lQ M mQ ne hit eq
  have eqF : coloring L = coloring M := Fin.ext eq
  by_cases lp : L ∈ P <;> by_cases mp : M ∈ P
  · have same := inj (by simpa [coloring,lp,mp] using eqF)
    apply ne
    rw [(repr L lp).choose_spec,(repr M mp).choose_spec,same]
  · have := mixed L M lp (bulk_of_not mQ mp) hit
    exact this (by simpa [coloring,lp,mp] using eqF)
  · have := mixed M L mp (bulk_of_not lQ lp) (by simpa [inter_comm] using hit)
    exact this (by simpa [coloring,lp,mp] using eqF.symm)
  · exact proper _ (bulk_of_not lQ lp) _ (bulk_of_not mQ mp) ne hit
      (by simpa [coloring,lp,mp] using eqF)

/-- Use a separate color for each quad and extend through at most six pairs. -/
theorem color_six_pairs_triples_quads (g : EFLLeeg15.Lineair Q)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (p6 : count Q 2 ≤ 6)
    (k : ℕ) (u : k + count Q 4 ≤ 13)
    (t : EFLCritical.Colorable (Q.filter (·.card = 3)) k) : EFL13Completion.Colorable Q := by
  obtain ⟨c,proper,small,large,sep⟩ := color_with_partition k u t cap
  have col : EFLCritical.Colorable (bulk Q) 13 := by
    refine ⟨fun L => (c L).val,fun L _ => (c L).isLt,?_⟩
    intro L l M m ne hit eq
    exact proper L l M m ne hit (Fin.ext eq)
  rcases lift_over_six_pairs_or_star Q g p6 col with done | ⟨x,xd,sx⟩
  · exact done
  · exact star_case g cap xd sx k c proper small large sep

/-- Every exact rank-four family with at most six pairs, eighteen triples, and three quads is 13-colorable. -/
theorem color_six_pairs_three_quads (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 4)
    (p6 : count Q 2 ≤ 6) (t18 : count Q 3 ≤ 18) (q3 : count Q 4 ≤ 3) :
    EFL13Completion.Colorable Q := by
  have t := triples_colorable_ten (triples Q)
    (fun L l M m ne => g.linear L (mem_filter.mp l).1 M (mem_filter.mp m).1 ne) (fun _ l => (mem_filter.mp l).2) t18
  exact color_six_pairs_triples_quads g cap p6 10 (by omega) t

/-- Two quads and at most twenty-one triples use a separated eleven-plus-two palette. -/
theorem color_six_pairs_two_quads (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 4)
    (p6 : count Q 2 ≤ 6) (t21 : count Q 3 ≤ 21) (q2 : count Q 4 ≤ 2) :
    EFL13Completion.Colorable Q := by
  have t := EFLM26OneQuad.triples_colorable_eleven (triples Q)
    (fun L l M m ne => g.linear L (mem_filter.mp l).1 M (mem_filter.mp m).1 ne) (fun _ l => (mem_filter.mp l).2) t21
  exact color_six_pairs_triples_quads g cap p6 11 (by omega) t

theorem m28_p6_t20_q2_f0_colorable (Q : Family)
    (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q) (cover : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (p6 : count Q 2 = 6) (t20 : count Q 3 = 20)
    (q2 : count Q 4 = 2) (f0 : count Q 5 = 0) : EFL13Completion.Colorable Q := by
  have rank (L : Line) (l : L ∈ Q) : L.card ≤ 4 := by
    have b := cap L l
    by_contra! h
    have pos : 0 < count Q 5 := card_pos.mpr ⟨L,mem_filter.mpr ⟨l,by omega⟩⟩
    omega
  exact color_six_pairs_two_quads ⟨size,lin,cover⟩ rank p6.le (by omega) q2.le

theorem m27_p6_t18_q3_colorable (Q : Family)
    (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q) (cover : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (p6 : count Q 2 = 6) (t18 : count Q 3 = 18) (q3 : count Q 4 = 3) :
    EFL13Completion.Colorable Q :=
  color_six_pairs_three_quads ⟨size,lin,cover⟩ cap p6.le t18.le q3.le

/-- The wrapper for the profile register, where absence of fives is explicit. -/
theorem m27_p6_t18_q3_f0_colorable (Q : Family)
    (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q) (cover : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (p6 : count Q 2 = 6) (t18 : count Q 3 = 18)
    (q3 : count Q 4 = 3) (f0 : count Q 5 = 0) : EFL13Completion.Colorable Q := by
  apply m27_p6_t18_q3_colorable Q size lin cover ?_ p6 t18 q3
  intro L l
  have b := cap L l
  by_contra! h
  have pos : 0 < count Q 5 := card_pos.mpr ⟨L,mem_filter.mpr ⟨l,by omega⟩⟩
  omega

end EFLM27Structural
