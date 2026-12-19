module
public import EFL13.Anker25
@[expose] public section

namespace EFL13M25
open Finset EFL13Geometry
variable {Q : Family} {F : Line}

private theorem convert (col : EFLCritical.Colorable Q 13) : EFL13Completion.Colorable Q := by
  obtain ⟨c,bound,proper⟩ := col
  refine ⟨fun L => ⟨c L.val,bound _ L.property⟩, ?_⟩
  intro L M ne meet eq
  obtain ⟨x,hx,hy⟩ := meet
  exact proper _ L.property _ M.property (fun e => ne (Subtype.ext e))
    ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩ (congrArg Fin.val eq)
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

private theorem twelve_with_reserved_outside (size : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : Linear Q) (cover : Covers Q) (hF : F ∈ Q) (cF : F.card = 5)
    (anchoredCol : EFLCritical.Colorable (m24_anchored Q F) 12)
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
    exact badB (EFLCritical.restrict bsub anchoredCol)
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
theorem colour_or_exterior (size : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : Linear Q) (cover : Covers Q) (hF : F ∈ Q) (cF : F.card = 5)
    (budget : ∑ L ∈ Q.erase F, (L.card - 1) = 44)
    (anchoredCol : EFLCritical.Colorable (m24_anchored Q F) 12) :
    EFL13Completion.Colorable Q ∨ (∃ T U : Line, T ≠ U ∧ T.card = 3 ∧ U.card = 3 ∧
      (T ∩ U).Nonempty ∧ m24_exterior Q F = {T,U}) ∨
    ∃ x : Fin 13, (m24_exterior Q F).card = 4 ∧
      ∀ L ∈ m24_exterior Q F, L.card = 2 ∧ x ∈ L := by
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
      refine twelve_with_reserved_outside size lin cover hF cF anchoredCol (R := X) (filter_subset _ _) dis few ?_
      intro M hm
      obtain ⟨e,x⟩ := mem_sdiff.mp hm
      have n3 : ¬ 3 ≤ M.card := fun h => x (mem_filter.mpr ⟨e,h⟩)
      have := size M (subE e)
      omega
    · refine Or.inr (Or.inl ?_)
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
    rcases disjoint_pair_or_star cE allpair with ⟨L,hL,M,hM,d⟩ | ⟨x,hx⟩
    swap
    · exact Or.inr (Or.inr ⟨x,cE,fun M hM => ⟨allpair M hM,hx M hM⟩⟩)
    have diff : L ≠ M := by
      intro e
      subst M
      have lo := allpair L hL
      have em : L = ∅ := disjoint_self.mp d
      simp [em] at lo
    have sub : ({L,M} : Family) ⊆ E := insert_subset hL (singleton_subset_iff.mpr hM)
    apply Or.inl
    refine twelve_with_reserved_outside size lin cover hF cF anchoredCol (R := {L,M}) sub ?_ ?_ ?_
    · intro P hP N hN neq
      simp only [mem_insert,mem_singleton] at hP hN
      rcases hP with rfl | rfl <;> rcases hN with rfl | rfl
      · exact (neq rfl).elim
      · exact d
      · exact d.symm
      · exact (neq rfl).elim
    · rw [card_sdiff_of_subset sub,cE,card_pair diff]
    · exact fun P hP => allpair P (mem_sdiff.mp hP).1

end EFL13M25
