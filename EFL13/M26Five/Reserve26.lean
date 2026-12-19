module
public import EFL13.M26Five.Anker26
@[expose] public section

namespace EFL13M26FiveQuads
open Finset EFL13Geometry EFL13M25TwoQuads
variable {Q : Family} {F : Line}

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

theorem reserve_colour {G R : Family} (col : EFLCritical.Colorable G 12)
    (apart : ∀ L ∈ R, ∀ M ∈ R, L ≠ M → Disjoint L M) :
    EFLCritical.Colorable (G ∪ R) 13 := by
  obtain ⟨a,bound,proper⟩ := col
  let c (L : Line) := if L ∈ R then 12 else a L
  have inside {L : Line} (h : L ∈ G ∪ R) (n : L ∉ R) : L ∈ G :=
    (mem_union.mp h).resolve_right n
  refine ⟨c, ?_, ?_⟩
  · intro L hl
    by_cases h : L ∈ R
    · simp [c,h]
    · have low := bound L (inside hl h)
      simp [c,h]; omega
  · intro L hl M hm ne meet
    by_cases r : L ∈ R <;> by_cases s : M ∈ R
    · obtain ⟨x,hx⟩ := meet
      exact False.elim (disjoint_left.mp (apart L r M s ne) (mem_inter.mp hx).1 (mem_inter.mp hx).2)
    · have low := bound M (inside hm s)
      simp [c,r,s]; omega
    · have low := bound L (inside hl r)
      simp [c,r,s]; omega
    · simpa [c,r,s] using proper L (inside hl r) M (inside hm s) ne meet

theorem convert26 (c : EFLCritical.Colorable Q 13) : EFL13Completion.Colorable Q := by
  obtain ⟨col,bound,proper⟩ := c
  refine ⟨fun L => ⟨col L.val,bound _ L.property⟩, ?_⟩
  intro L M ne meet eq
  obtain ⟨x,hx,hy⟩ := meet
  exact proper _ L.property _ M.property (fun e => ne (Subtype.ext e))
    ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩ (congrArg Fin.val eq)

theorem reserved (B : Family) (sub : B ⊆ exterior Q F)
    (apart : ∀ L ∈ B, ∀ M ∈ B, L ≠ M → Disjoint L M) :
    ∀ L ∈ insert F B, ∀ M ∈ insert F B, L ≠ M → Disjoint L M := by
  intro L hl M hm ne
  rcases mem_insert.mp hl with rfl | l
  · rcases mem_insert.mp hm with rfl | m
    · exact (ne rfl).elim
    · exact ((mem_filter.mp (sub m)).2).symm
  · rcases mem_insert.mp hm with rfl | m
    · exact (mem_filter.mp (sub l)).2
    · exact apart L l M m ne

theorem rank_split26 (k : Nat) (f5 : F.card = 5) (ne : k ≠ 5) :
    (atRank (anchored Q F) k).card + (atRank (exterior Q F) k).card = count Q k := by
  have dis : Disjoint (atRank (anchored Q F) k) (atRank (exterior Q F) k) :=
    (m24_split_around Q F).2.mono (filter_subset _ _) (filter_subset _ _)
  rw [← card_union_of_disjoint dis]
  congr 1
  ext L
  simp only [m24_atRank,mem_union,mem_filter]
  constructor
  · rintro (⟨a,c⟩ | ⟨b,c⟩)
    · exact ⟨(mem_erase.mp (mem_left a)).2,c⟩
    · exact ⟨(mem_erase.mp (mem_right b)).2,c⟩
  · rintro ⟨q,c⟩
    have nf : L ≠ F := fun e => ne (c.symm.trans (e ▸ f5))
    have part : L ∈ anchored Q F ∪ exterior Q F := by
      rw [(m24_split_around Q F).1]
      exact mem_erase.mpr ⟨nf,q⟩
    exact (mem_union.mp part).imp (fun a => ⟨a,c⟩) (fun b => ⟨b,c⟩)

theorem exterior_pair_bound26 (g : EFLLeeg15.Lineair Q) (f5 : F.card = 5)
    {D : Family} (subD : D ⊆ exterior Q F) {L : Line}
    (lD : L ∈ D) (l2 : L.card = 2) :
    (EFLCritical.neighbors (anchored Q F ∪ D) L).card ≤ 10 + (D.card-1) := by
  let A := anchored Q F
  have incl : EFLCritical.neighbors (A ∪ D) L ⊆ L.biUnion (star A) ∪ D.erase L := by
    intro M hM
    obtain ⟨he,z,hz⟩ := mem_filter.mp hM
    obtain ⟨ne,inside⟩ := mem_erase.mp he
    obtain ⟨zl,zm⟩ := mem_inter.mp hz
    rcases mem_union.mp inside with a | d
    · exact mem_union_left _ (mem_biUnion.mpr ⟨z,zl,mem_filter.mpr ⟨a,zm⟩⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨ne,d⟩)
  have each (x : Fin 13) (hx : x ∈ L) : (star A x).card ≤ 5 := by
    have out : x ∉ F := fun h => disjoint_left.mp (mem_filter.mp (subD lD)).2 hx h
    have b := EFLReserveRows.row_outside g
      (fun N hN => (mem_erase.mp (mem_left hN)).2) (fun N hN => (mem_filter.mp hN).2) out
    rwa [f5] at b
  have rows := (card_biUnion_le (s := L) (t := star A)).trans (sum_le_sum each)
  rw [sum_const,l2] at rows
  change (L.biUnion (star A)).card ≤ 10 at rows
  have b := (card_le_card incl).trans (card_union_le _ _)
  rw [card_erase_of_mem lD] at b
  exact b.trans (Nat.add_le_add_right rows _)

theorem reserve_pairs26 (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (f5 : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4)
    (pa : (atRank (anchored Q F) 2).card ≤ 11)
    (qa : (atRank (anchored Q F) 4).card = 5)
    (pairs : ∀ L ∈ exterior Q F, L.card = 2)
    {R : Family} (rE : R ⊆ exterior Q F)
    (apart : ∀ L ∈ R, ∀ M ∈ R, L ≠ M → Disjoint L M)
    (few : ((exterior Q F) \ R).card ≤ 3)
    (obstruct : ((exterior Q F) \ R).card = 3 →
      ∃ L ∈ anchored Q F, (EFLCritical.neighbors (anchored Q F ∪ (exterior Q F \ R)) L).card ≤ 11 ∧
        ∀ P ∈ exterior Q F \ R, (P ∩ L).Nonempty) : EFL13Completion.Colorable Q := by
  let A := anchored Q F
  let E := exterior Q F
  let D := E \ R
  let G := A ∪ D
  have ca : EFLCritical.Colorable A 12 := by
    have c := anchored_plus26 (C := ∅) g hF f5 rk (Or.inr ⟨qa,pa⟩) (empty_subset _) (by simp) (by simp)
    simpa [A] using c
  have cg : EFLCritical.Colorable G 12 := by
    by_contra bad
    obtain ⟨B,hB,badB,_,crit⟩ := EFLCritical.critical_core G bad
    have sub : B ⊆ A := by
      intro P hP
      have u := hB hP
      change P ∈ A ∪ D at u
      rcases mem_union.mp u with a | d
      · exact a
      · exfalso
        have subD : D ⊆ E := sdiff_subset
        have p2 := pairs P (subD d)
        have upper := exterior_pair_bound26 g f5 subD d p2
        change (EFLCritical.neighbors G P).card ≤ 10 + (D.card-1) at upper
        have deg := crit P hP
        have mono := card_le_card (neigh_mono hB P)
        change D.card ≤ 3 at few
        have d3 : D.card = 3 := by omega
        obtain ⟨L,al,low,meets⟩ := obstruct d3
        have gone : L ∉ B := by
          intro hl
          have b := (card_le_card (neigh_mono hB L)).trans low
          have := crit L hl
          omega
        have ne : L ≠ P := fun e => gone (e ▸ hP)
        have n : L ∈ EFLCritical.neighbors G P := mem_filter.mpr
          ⟨mem_erase.mpr ⟨ne,mem_union_left _ al⟩,meets P d⟩
        have smaller : EFLCritical.neighbors B P ⊆ (EFLCritical.neighbors G P).erase L := by
          intro M hm
          have hMB := (mem_erase.mp (mem_filter.mp hm).1).2
          exact mem_erase.mpr ⟨fun e => gone (e ▸ hMB),neigh_mono hB P hm⟩
        have b := card_le_card smaller
        rw [card_erase_of_mem n] at b
        change (EFLCritical.neighbors G P).card ≤ _ at upper
        omega
    exact badB (EFLCritical.restrict sub ca)
  have col := reserve_colour cg (reserved R rE apart)
  apply convert26
  refine EFLCritical.restrict ?_ col
  intro L hL
  by_cases ne : L = F
  · subst L
    exact mem_union_right _ (mem_insert_self _ _)
  have h : L ∈ A ∪ E := by
    change L ∈ anchored Q F ∪ exterior Q F
    rw [(m24_split_around Q F).1]
    exact mem_erase.mpr ⟨ne,hL⟩
  rcases mem_union.mp h with ar | ex
  · exact mem_union_left _ (mem_union_left _ ar)
  · by_cases rb : L ∈ R
    · exact mem_union_right _ (mem_insert_of_mem rb)
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨ex,rb⟩))

private theorem star_low_anchor (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (f5 : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4)
    (p7 : (atRank (anchored Q F) 2).card ≤ 7)
    (e4 : (exterior Q F).card = 4) (pairs : ∀ L ∈ exterior Q F, L.card = 2)
    {x : Fin 13} (common : ∀ L ∈ exterior Q F, x ∈ L)
    {D : Family} (few : D.card ≤ 3) :
    ∃ L ∈ anchored Q F, x ∈ L ∧ (EFLCritical.neighbors (anchored Q F ∪ D) L).card ≤ 11 := by
  let A := anchored Q F
  let E := exterior Q F
  obtain ⟨P,hP⟩ := card_pos.mp (show 0 < E.card by rw [e4]; decide)
  have outside : x ∉ F := fun xf => disjoint_left.mp (mem_filter.mp hP).2 (common P hP) xf
  have w := exterior_point g hF f5 outside
  have e : star E x = E := filter_true_of_mem (fun L hl => common L hl)
  have ew : (∑ L ∈ E, (L.card-1)) = 4 := by
    rw [sum_congr rfl (fun L hL => by rw [pairs L hL]),sum_const,e4]
    rfl
  change (∑ L ∈ star E x, (L.card-1)) ≤ 2 + (rowRank A x 2).card at w
  rw [e,ew] at w
  obtain ⟨L,hL,M,hM,ne⟩ := one_lt_card.mp (show 1 < (rowRank A x 2).card by omega)
  obtain ⟨hl,kL⟩ := mem_filter.mp hL
  obtain ⟨hm,kM⟩ := mem_filter.mp hM
  obtain ⟨la,xl⟩ := mem_filter.mp hl
  obtain ⟨ma,xm⟩ := mem_filter.mp hm
  obtain ⟨u,ul,uf⟩ := not_disjoint_iff.mp (mem_filter.mp la).2
  obtain ⟨v,vm,vf⟩ := not_disjoint_iff.mp (mem_filter.mp ma).2
  have uv : u ≠ v := by
    intro e
    have neq : u ≠ x := fun z => outside (z ▸ uf)
    exact ne (EFLLeeg15.uniekL g (mem_erase.mp (mem_left la)).2 (mem_erase.mp (mem_left ma)).2
      neq ul xl (e ▸ vm) xm)
  have rowPair (z : Fin 13) (zf : z ∈ F) (big : 6 ≤ (star A z).card) : 4 ≤ (rowRank A z 2).card := by
    have ⟨a,b⟩ := m24_row_arithmetic g hF f5 rk zf
    change (star A z).card = _ at a
    change (rowRank A z 2).card + 2*(rowRank A z 3).card + 3*(rowRank A z 4).card = 8 at b
    change (star A z).card = (rowRank A z 2).card + (rowRank A z 3).card + (rowRank A z 4).card at a
    omega
  have sum : (rowRank A u 2).card + (rowRank A v 2).card ≤ (atRank A 2).card := by
    have h : ({u,v} : Line) ⊆ F := insert_subset uf (singleton_subset_iff.mpr vf)
    have b := sum_le_sum_of_subset_of_nonneg h (f := fun z => (rowRank A z 2).card) (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simpa using uv),sum_singleton,show (∑ z ∈ F,(rowRank A z 2).card) =
      (atRank A 2).card from anchored_rank_sum g.linear hF 2] at b
    exact b
  have low : (star A u).card ≤ 5 ∨ (star A v).card ≤ 5 := by
    by_contra! contra
    have a := rowPair u uf (by omega)
    have b := rowPair v vf (by omega)
    change (atRank A 2).card ≤ 7 at p7
    omega
  have result (N : Line) (nA : N ∈ A) (nx : x ∈ N) (n2 : N.card = 2)
      (z : Fin 13) (zf : z ∈ F) (zn : z ∈ N) (rs : (star A z).card ≤ 5) :
      ∃ L ∈ A, x ∈ L ∧ (EFLCritical.neighbors (A ∪ D) L).card ≤ 11 := by
    refine ⟨N,nA,nx,?_⟩
    have b := EFLReserveRows.anchored_neighbors (H := A ∪ D) g hF f5 (fun L hL => mem_left hL)
      (fun L hL => (mem_filter.mp hL).2) nA zf zn
    have inc : EFLCritical.neighbors (A ∪ D) N \ A ⊆ D := by
      intro M m
      obtain ⟨hn,no⟩ := mem_sdiff.mp m
      exact (mem_union.mp (mem_erase.mp (mem_filter.mp hn).1).2).resolve_left no
    have c := (card_le_card inc).trans few
    change _ ≤ (star A z).card - 1 + 4*(N.card-1) + (EFLCritical.neighbors (A ∪ D) N \ A).card at b
    omega
  rcases low with low | low
  · exact result L la xl kL u uf ul low
  · exact result M ma xm kM v vf vm low

theorem all_exterior_pairs26 (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (f5 : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4) (p11 : count Q 2 = 11) (q5 : count Q 4 = 5)
    (e4 : (exterior Q F).card = 4) (pairs : ∀ L ∈ exterior Q F, L.card = 2) :
    EFL13Completion.Colorable Q := by
  let E := exterior Q F
  have eq2 : atRank E 2 = E := filter_true_of_mem pairs
  have eq4 : atRank E 4 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro L h
    obtain ⟨le,l4⟩ := mem_filter.mp h
    have := pairs L le
    omega
  have pa := rank_split26 (Q := Q) 2 f5 (by decide)
  have qa := rank_split26 (Q := Q) 4 f5 (by decide)
  change (atRank (anchored Q F) 2).card + (atRank E 2).card = _ at pa
  change (atRank (anchored Q F) 4).card + (atRank E 4).card = _ at qa
  rw [eq2,e4,p11] at pa
  rw [eq4,card_empty,q5,add_zero] at qa
  rcases disjoint_pair_or_star e4 pairs with dis | starE
  · obtain ⟨A,aE,B,bE,d⟩ := dis
    have ne : A ≠ B := by
      intro e
      subst B
      have lo := pairs A aE
      have em : A = ∅ := disjoint_self.mp d
      simp [em] at lo
    have rE : ({A,B} : Family) ⊆ E := insert_subset aE (singleton_subset_iff.mpr bE)
    have two : (E \ {A,B}).card = 2 := by rw [card_sdiff_of_subset rE,e4,card_pair ne]
    refine reserve_pairs26 g hF f5 rk (by omega) qa pairs rE ?_ (by change (E \ {A,B}).card ≤ 3; omega) ?_
    · intro L hl M hm nd
      simp only [mem_insert,mem_singleton] at hl hm
      rcases hl with rfl | rfl <;> rcases hm with rfl | rfl
      · exact (nd rfl).elim
      · exact d
      · exact d.symm
      · exact (nd rfl).elim
    · intro three
      change (E \ {A,B}).card = 3 at three
      omega
  · obtain ⟨x,common⟩ := starE
    obtain ⟨P,pe⟩ := card_pos.mp (show 0 < E.card by rw [e4]; decide)
    have rE : ({P} : Family) ⊆ E := singleton_subset_iff.mpr pe
    have three : (E \ {P}).card = 3 := by rw [card_sdiff_of_subset rE,e4,card_singleton]
    refine reserve_pairs26 g hF f5 rk (by omega) qa pairs rE ?_ (by change (E \ {P}).card ≤ 3; omega) ?_
    · intro L hl M hm ne
      rw [mem_singleton] at hl hm
      exact (ne (hl.trans hm.symm)).elim
    · intro _
      obtain ⟨L,al,xl,low⟩ := star_low_anchor g hF f5 rk (by omega) e4 pairs common three.le
      exact ⟨L,al,low,fun P hp => ⟨x,mem_inter.mpr ⟨common P (mem_sdiff.mp hp).1,xl⟩⟩⟩

end EFL13M26FiveQuads
