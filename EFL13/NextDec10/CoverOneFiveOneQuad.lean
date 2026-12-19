module
public import EFL13.NextDec10.CoverPairGraph
@[expose] public section

namespace EFLNextDec10
open Finset EFL13Geometry EFLThreeFivesM25

def pairs (H : Family) : Family := H.filter (·.card = 2)

private theorem pair_linear (H : Family) : PairGraph (pairs H) :=
  fun _ h => (mem_filter.mp h).2

private theorem deg_mono {G H : Family} (sub : G ⊆ H) (x : Fin 13) :
    deg G x ≤ deg H x := card_le_card (filter_subset_filter _ sub)

private theorem degree_split {G H : Family} (sub : H ⊆ G) (x : Fin 13) :
    deg H x + deg (G \ H) x = deg G x := by
  have eq : incident G x \ incident H x = incident (G \ H) x := by
    ext L
    simp [incident,mem_sdiff,mem_filter]
    grind
  unfold deg
  have inc : incident H x ⊆ incident G x := filter_subset_filter _ sub
  rw [← eq,card_sdiff_of_subset inc]
  have b := deg_mono sub x
  exact Nat.add_sub_of_le b

private theorem degree_identity {Q : Family} (g : EFLLeeg15.Lineair Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) {A F : Line}
    (quad : Q.filter (·.card = 4) = {A}) (five : Q.filter (·.card = 5) = {F})
    (x : Fin 13) :
    2 * deg Q x + (if x ∈ A then 1 else 0) + 2 * (if x ∈ F then 1 else 0) =
      12 + deg (pairs Q) x := by
  let R := incident Q x
  have counts (k : Nat) : R.filter (·.card = k) = incident (Q.filter (·.card = k)) x := by
    simp [R,incident,filter_filter,and_comm]
  have sumEq :
      ∑ L ∈ R, (2 + (if L.card = 4 then 1 else 0) + (if L.card = 5 then 2 else 0)) =
        ∑ L ∈ R, ((L.card - 1) + (if L.card = 2 then 1 else 0)) := by
    apply sum_congr rfl
    intro L hl
    have hlQ := (mem_filter.mp hl).1
    have lo := g.size L hlQ
    have up := cap L hlQ
    interval_cases L.card <;> decide
  simp only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id] at sumEq
  have total : ∑ L ∈ R, (L.card - 1) = 12 := EFLLeeg15.graadL g x
  rw [counts 4,counts 5,counts 2,quad,five,total] at sumEq
  simp only [mul_one] at sumEq
  change _ + _ + _ = 12 + deg (pairs Q) x at sumEq
  change 2 * R.card + _ + _ = _
  by_cases a : x ∈ A <;> by_cases f : x ∈ F <;>
    simp [incident,filter_singleton,a,f,Nat.mul_comm] at sumEq ⊢ <;> exact sumEq

private theorem neighbors_pair_bound {H : Family} {x y : Fin 13}
    (h : ({x,y} : Line) ∈ H) :
    (EFLCritical.neighbors H {x,y}).card + 2 ≤ deg H x + deg H y := by
  have sub : EFLCritical.neighbors H {x,y} ⊆
      (incident H x).erase {x,y} ∪ (incident H y).erase {x,y} := by
    intro L hl
    obtain ⟨hl,z,hz⟩ := mem_filter.mp hl
    obtain ⟨zxy,zL⟩ := mem_inter.mp hz
    obtain ⟨ne,hL⟩ := mem_erase.mp hl
    rcases mem_insert.mp zxy with rfl | hz
    · exact mem_union_left _ (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hL,zL⟩⟩)
    · obtain rfl := mem_singleton.mp hz
      exact mem_union_right _ (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hL,zL⟩⟩)
  have bd := (card_le_card sub).trans (card_union_le _ _)
  have hx : {x,y} ∈ incident H x := mem_filter.mpr ⟨h,by simp⟩
  have hy : {x,y} ∈ incident H y := mem_filter.mpr ⟨h,by simp⟩
  rw [card_erase_of_mem hx,card_erase_of_mem hy] at bd
  have xnz := card_pos.mpr ⟨_,hx⟩
  have ynz := card_pos.mpr ⟨_,hy⟩
  unfold deg
  omega

private theorem lost_pair_degree {Q H : Family} (sub : H ⊆ Q) (x : Fin 13) :
    deg H x + deg (pairs Q) x ≤ deg Q x + deg (pairs H) x := by
  have pairSub : pairs H ⊆ pairs Q := filter_subset_filter _ sub
  have sub' : pairs Q \ pairs H ⊆ Q \ H := by
    intro L l
    obtain ⟨lQ,no⟩ := mem_sdiff.mp l
    exact mem_sdiff.mpr ⟨(mem_filter.mp lQ).1,
      fun h => no (mem_filter.mpr ⟨h,(mem_filter.mp lQ).2⟩)⟩
  have lost := deg_mono sub' x
  have total := degree_split sub x
  have small := degree_split pairSub x
  omega

private theorem changed_points_bound {G H : Family} (gp : PairGraph G) (sub : H ⊆ G) :
    ((G \ H).biUnion id).card ≤ 2 * (G.card - H.card) := by
  have bd : ((G \ H).biUnion id).card ≤ ∑ L ∈ G \ H, L.card := card_biUnion_le
  rw [sum_congr rfl (fun L hl => gp L (mem_sdiff.mp hl).1),sum_const,
    nsmul_eq_mul,Nat.cast_id,card_sdiff_of_subset sub] at bd
  omega

private theorem unchanged_degree {G H : Family} (sub : H ⊆ G) {x : Fin 13}
    (out : x ∉ (G \ H).biUnion id) : deg G x = deg H x := by
  have empty : incident (G \ H) x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro L hl
    obtain ⟨diff,xl⟩ := mem_filter.mp hl
    exact out (mem_biUnion.mpr ⟨L,diff,xl⟩)
  have eq := degree_split sub x
  unfold deg at eq ⊢
  rw [empty,card_empty] at eq
  omega

private theorem five_cross {Q : Family} (g : EFLLeeg15.Lineair Q) {F : Line}
    (fQ : F ∈ Q) {x : Fin 13} (out : x ∉ F)
    (noPair : ∀ y ∈ F, ({x,y} : Line) ∉ pairs Q) :
    F.card + deg (pairs Q) x ≤ deg Q x := by
  classical
  have covered (y : F) : ∃ L ∈ Q, x ∈ L ∧ y.val ∈ L :=
    g.cover x y.val (fun he => out (he.symm ▸ y.property))
  let L (y : F) := Classical.choose (covered y)
  have props (y : F) := Classical.choose_spec (covered y)
  have big (y : F) : L y ∈ incident Q x \ incident (pairs Q) x := by
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨(props y).1,(props y).2.1⟩,fun h => ?_⟩
    have sz := (mem_filter.mp (mem_filter.mp h).1).2
    have ne : x ≠ y.val := fun he => out (he.symm ▸ y.property)
    have sub : ({x,y.val} : Line) ⊆ L y :=
      insert_subset (props y).2.1 (singleton_subset_iff.mpr (props y).2.2)
    have e := eq_of_subset_of_card_le sub (by rw [sz,card_pair ne])
    exact noPair y.val y.property (e.symm ▸ (mem_filter.mp h).1)
  have inj : Function.Injective L := by
    intro y z e
    by_contra no
    have ne : y.val ≠ z.val := fun h => no (Subtype.ext h)
    have zz : z.val ∈ L z := (props z).2.2
    have zy : z.val ∈ L y := e.symm ▸ zz
    have same : L y = F := EFLLeeg15.uniekL g (props y).1 fQ ne (props y).2.2
      zy y.property z.property
    exact out (same ▸ (props y).2.1)
  have low := card_le_card (image_subset_iff.mpr (fun z hz => big z) :
    (univ : Finset F).image L ⊆ incident Q x \ incident (pairs Q) x)
  have hsub : incident (pairs Q) x ⊆ incident Q x := filter_subset_filter _ (filter_subset _ _)
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,card_sdiff_of_subset hsub] at low
  have le : deg (pairs Q) x ≤ deg Q x := card_le_card hsub
  change F.card ≤ deg Q x - deg (pairs Q) x at low
  omega

theorem oneFiveOneQuad_eightPairs (Q : Family) (g : EFLLeeg15.Lineair Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (p8 : count Q 2 ≤ 8) (t21 : count Q 3 ≤ 21)
    (q1 : count Q 4 = 1) (f1 : count Q 5 = 1) : EFL13Completion.Colorable Q := by
  classical
  obtain ⟨A,quad⟩ := card_eq_one.mp q1
  obtain ⟨F,five⟩ := card_eq_one.mp f1
  have aMem : A ∈ Q.filter (·.card = 4) := quad ▸ mem_singleton_self A
  have fMem : F ∈ Q.filter (·.card = 5) := five ▸ mem_singleton_self F
  have a4 := (mem_filter.mp aMem).2
  have f5 := (mem_filter.mp fMem).2
  apply EFLM26OneQuad.to_completion
  by_contra bad
  obtain ⟨H,sub,badH,_,crit⟩ := EFLCritical.critical_core Q bad
  let G := pairs Q
  let B := pairs H
  have bSub : B ⊆ G := filter_subset_filter _ sub
  have few : G.card ≤ 8 := p8
  have bFew := (card_le_card bSub).trans few
  have ambient (x : Fin 13) :
      2 * deg Q x + (if x ∈ A then 1 else 0) + 2 * (if x ∈ F then 1 else 0) =
        12 + deg G x := degree_identity g cap quad five x
  have odd (x : Fin 13) : deg G x % 2 = (if x ∈ A then 1 else 0) := by
    have d := ambient x
    split_ifs at d ⊢ <;> omega
  have reserve (x : Fin 13) :
      2 * deg H x + deg G x + 2 * (if x ∈ F then 1 else 0) ≤ 12 + 2 * deg B x := by
    have d := ambient x
    have lost := lost_pair_degree sub x
    change deg H x + deg G x ≤ deg Q x + deg B x at lost
    omega
  have half (x : Fin 13) : deg H x + (if x ∈ F then 1 else 0) ≤ 6 + deg B x / 2 := by
    have r := reserve x
    have s := deg_mono bSub x
    omega
  have pair_end {x y : Fin 13} (h : ({x,y} : Line) ∈ B) :
      15 ≤ deg H x + deg H y := by
    have m := (mem_filter.mp h).1
    have a := crit _ m
    have b := neighbors_pair_bound m
    omega
  by_cases pop : B.Nonempty
  · have c (x y : Fin 13) (_ : x ≠ y) (l : ({x,y} : Line) ∈ B) :
        3 ≤ deg B x / 2 + deg B y / 2 := by
      have s := pair_end l
      have bx := half x
      have by' := half y
      omega
    let changed := (G \ B).biUnion id
    have changeBd : changed.card ≤ 2 * (G.card - B.card) :=
      changed_points_bound (pair_linear _) bSub
    rcases critical_pair_shape (pair_linear _) bFew pop c with ⟨x,hx,star⟩ | ⟨many,even⟩
    · change 6 ≤ deg B x at hx
      have eq : incident B x = B := filter_true_of_mem (by intro L h; exact star L h)
      have degCard : deg B x = B.card := congrArg Finset.card eq
      have leaves (y : Fin 13) (hy : y ∈ around B x) : deg B y = 1 := by
        unfold deg
        rw [incident_eq_singleton (pair_linear _) (flip_around hy) star,card_singleton]
      have inc : around B x ⊆ A ∪ changed := by
        intro y hy
        by_cases no : y ∈ changed
        · exact mem_union_right _ no
        have un := unchanged_degree bSub no
        have dy := leaves y hy
        have o := odd y
        by_cases ay : y ∈ A
        · exact mem_union_left _ ay
        · simp [ay,un,dy] at o
      have lim := (card_le_card inc).trans (card_union_le _ _)
      rw [card_around (pair_linear _),a4] at lim
      change deg B x ≤ 4 + changed.card at lim
      have six : deg B x = 6 := by omega
      obtain ⟨y,hy⟩ : (around B x).Nonempty :=
        card_pos.mp (by rw [card_around (pair_linear _),six]; decide)
      have pairh := (around_iff.mp hy).2
      have xhi : 9 ≤ deg H x := by
        have b := half y
        have d := leaves y hy
        have e := pair_end pairh
        omega
      have xout : x ∉ F := by
        intro hh
        have b := half x
        rw [six,ite_eq_left hh] at b
        omega
      have pExact : deg G x = 6 := by
        have b := reserve x
        have l := deg_mono bSub x
        rw [six,ite_eq_right xout] at b
        omega
      have allPairs : incident B x = incident G x := by
        apply eq_of_subset_of_card_le (filter_subset_filter _ bSub)
        change deg G x ≤ deg B x
        omega
      have fNoPair (y : Fin 13) (yf : y ∈ F) : ({x,y} : Line) ∉ G := by
        intro hg
        have hI : ({x,y} : Line) ∈ incident G x := mem_filter.mpr ⟨hg,by simp⟩
        have hb := (mem_filter.mp (allPairs.symm ▸ hI)).1
        have yx : y ≠ x := fun he => xout (he ▸ yf)
        have dh := leaves y (around_iff.mpr ⟨yx,hb⟩)
        have l := pair_end hb
        have sy := half y
        have sx := half x
        rw [dh,ite_eq_left yf] at sy
        rw [six,ite_eq_right xout] at sx
        omega
      have cross := five_cross g (mem_filter.mp fMem).1 xout fNoPair
      have d := ambient x
      rw [f5,pExact] at cross
      rw [pExact,ite_eq_right xout] at d
      omega
    · change 7 ≤ B.card at many
      have incl : A ⊆ changed := by
        intro x hx
        by_contra no
        have un := unchanged_degree bSub no
        have o := odd x
        rw [ite_eq_left hx,un,even x] at o
        omega
      have bound := card_le_card incl
      omega
  let T := Q.filter (·.card = 3)
  let R := Q.filter (4 ≤ ·.card)
  have colT : EFLCritical.Colorable T 11 :=
    EFLM26OneQuad.triples_colorable_eleven T
      (fun L l M m ne => g.linear L (mem_filter.mp l).1 M (mem_filter.mp m).1 ne)
      (fun _ l => (mem_filter.mp l).2) t21
  have Rsub : R ⊆ ({A,F} : Family) := by
    intro L h
    obtain ⟨hq,lower⟩ := mem_filter.mp h
    have upper := cap L hq
    by_cases four : L.card = 4
    · have hh : L ∈ Q.filter (·.card = 4) := mem_filter.mpr ⟨hq,four⟩
      rw [quad] at hh
      exact mem_insert.mpr (Or.inl (mem_singleton.mp hh))
    · have hh : L ∈ Q.filter (·.card = 5) := mem_filter.mpr ⟨hq,by omega⟩
      rw [five] at hh
      exact mem_insert_of_mem (mem_singleton.mp hh ▸ mem_singleton_self F)
  have r2 : R.card ≤ 2 := (card_le_card Rsub).trans ((card_insert_le _ _).trans (by rw [card_singleton]))
  apply badH (EFLCritical.restrict _ (EFL13Pencils.join colT (EFL13Pencils.own r2)))
  intro L lH
  have lQ := sub lH
  have sz := g.size L lQ
  have ne : L.card ≠ 2 := fun e => pop ⟨L,mem_filter.mpr ⟨lH,e⟩⟩
  by_cases e : L.card = 3
  · exact mem_union_left _ (mem_filter.mpr ⟨lQ,e⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨lQ,by omega⟩)

theorem m28_p8_t18_q1_f1_colorable (Q : Family)
    (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q) (cover : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (p8 : count Q 2 = 8) (t18 : count Q 3 = 18)
    (q1 : count Q 4 = 1) (f1 : count Q 5 = 1) : EFL13Completion.Colorable Q :=
  oneFiveOneQuad_eightPairs Q ⟨size,lin,cover⟩ cap (by omega) (by omega) q1 f1

end EFLNextDec10
