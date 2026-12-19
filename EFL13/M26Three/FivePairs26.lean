module
public import EFL13.M26Three.TriplePairs26
@[expose] public section

namespace EFL13M26ThreeQuads
open Finset EFL13Geometry EFL13M25TwoQuads EFL13M26FiveQuads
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

private theorem star_or_triangle {E : Family} (pos : E.Nonempty)
    (pair : ∀ L ∈ E, L.card = 2) (inter : ∀ L ∈ E, ∀ M ∈ E, ¬ Disjoint L M) :
    (∃ x : Fin 13, ∀ L ∈ E, x ∈ L) ∨
    (∃ x y z : Fin 13, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ E = {{x,y},{y,z},{x,z}}) := by
  by_cases yes : ∃ x : Fin 13, ∀ L ∈ E, x ∈ L
  · exact Or.inl yes
  apply Or.inr
  push Not at yes
  have meet (L : Line) (hL : L ∈ E) (M : Line) (hM : M ∈ E) :
      ∃ x ∈ L, x ∈ M := not_disjoint_iff.mp (inter L hL M hM)
  obtain ⟨A,hA⟩ := pos
  obtain ⟨x,y,nxy,rfl⟩ := card_eq_two.mp (pair A hA)
  obtain ⟨B,hB,xB⟩ := yes x
  obtain ⟨a,ha,haB⟩ := meet {x,y} hA B hB
  have yB : y ∈ B := by
    rcases mem_insert.mp ha with rfl | ha
    · exact (xB haB).elim
    · rwa [mem_singleton.mp ha] at haB
  obtain ⟨z,nzy,rfl⟩ := pair_of_point (pair B hB) yB
  have nzx : z ≠ x := fun e => xB (e ▸ (by simp : z ∈ ({y,z} : Line)))
  obtain ⟨C,hC,yC⟩ := yes y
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
  rw [card_powersetCard,three] at b
  have distinct : ({x,y} : Line) ∉ ({{y,z},{x,z}} : Family) := by
    intro hm
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with he | he
    · have h : x ∈ ({y,z} : Line) := he ▸ mem_insert_self _ _
      simp [nxy,nzx.symm] at h
    · have h : y ∈ ({x,z} : Line) := he ▸ mem_insert_of_mem (mem_singleton_self _)
      simp [nxy.symm,nzy.symm] at h
  have last : ({y,z} : Line) ≠ {x,z} := by
    intro he
    have h : y ∈ ({x,z} : Line) := he ▸ mem_insert_self _ _
    simp [nxy.symm,nzy.symm] at h
  refine ⟨x,y,z,nxy,nzy.symm,nzx,?_⟩
  symm
  apply eq_of_subset_of_card_le (insert_subset hA (insert_subset hB (singleton_subset_iff.mpr hC)))
  rw [card_insert_of_notMem distinct,card_pair last]
  exact b

theorem pair_weight (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (f5 : F.card = 5)
    {x : Fin 13} (xo : x ∉ F) (pairs : ∀ L ∈ exterior Q F, L.card = 2) :
    (star (exterior Q F) x).card ≤ 2 + (rowRank (anchored Q F) x 2).card := by
  have b := exterior_point g hF f5 xo
  rw [sum_congr rfl (fun L hl => by rw [pairs L (mem_filter.mp hl).1]),sum_const] at b
  simpa using b

private theorem reserve_remainder (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q)
    (f5 : F.card = 5) (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4)
    (q3 : count Q 4 = 3) (pa : (atRank (anchored Q F) 2).card ≤ 3)
    {R D : Family} (re : R ⊆ exterior Q F) (de : D ⊆ exterior Q F)
    (pairs : ∀ L ∈ exterior Q F, L.card = 2) (few : D.card ≤ 3)
    (part : exterior Q F ⊆ R ∪ D)
    (sep : ∀ L ∈ R, ∀ M ∈ R, L ≠ M → Disjoint L M)
    (test : (∀ L ∈ D, ∀ M ∈ D, ¬ Disjoint L M) →
      ∃ x, 3 ≤ (star (exterior Q F) x).card ∧ (star D x).Nonempty) :
    EFL13Completion.Colorable Q := by
  apply remove_residual_pairs g hF f5 rk q3 re de sep part
  intro H hs hc P pd ph
  obtain ⟨_,allH,clique⟩ := residual_card_three g f5 de (fun L ld => pairs L (de ld)) few hs hc pd ph
  obtain ⟨x,high,U,hu⟩ := test clique
  obtain ⟨ud,ux⟩ := mem_filter.mp hu
  have xo : x ∉ F := fun xf => disjoint_left.mp (mem_filter.mp (de ud)).2 ux xf
  have w := pair_weight g hF f5 xo pairs
  obtain ⟨L,hl⟩ := card_pos.mp (show 0 < (rowRank (anchored Q F) x 2).card by omega)
  obtain ⟨lax,l2⟩ := mem_filter.mp hl
  obtain ⟨la,lx⟩ := mem_filter.mp lax
  obtain ⟨z,zl,zf⟩ := not_disjoint_iff.mp (mem_filter.mp la).2
  have a := row_pairs_lower g hF f5 rk zf
  have b := (row_pairs_bound (Q := Q) (F := F) z).trans pa
  have c := anchor_degree g hF f5 la l2 zf zl lx xo de
  have f : (star D x).card ≤ 3 := (card_le_card (filter_subset _ _)).trans few
  have no : L ∉ H := by
    intro lh
    have m := card_le_card (neigh_mono hs L)
    have h := hc L lh
    omega
  have meet : ({L} : Family) ⊆ EFLCritical.neighbors (anchored Q F ∪ D) U := by
    apply singleton_subset_iff.mpr
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_,mem_union_left _ la⟩,⟨x,mem_inter.mpr ⟨ux,lx⟩⟩⟩
    intro e
    exact disjoint_left.mp (m24_split_around Q F).2 la (e.symm ▸ de ud)
  exact peel_of_blockers g f5 de hs hc ud (pairs U (de ud)) (allH ud)
    (fun M m => (mem_singleton.mp m).symm ▸ no) meet (by simpa using few)

private theorem pair_reserve {U V : Line} (uv : Disjoint U V) :
    ∀ L ∈ ({U,V} : Family), ∀ M ∈ ({U,V} : Family), L ≠ M → Disjoint L M := by
  intro L hl M hm ne
  simp only [mem_insert,mem_singleton] at hl hm
  rcases hl with rfl | rfl <;> rcases hm with rfl | rfl
  · exact (ne rfl).elim
  · exact uv
  · exact uv.symm
  · exact (ne rfl).elim

private theorem singleton_reserve {U : Line} :
    ∀ L ∈ ({U} : Family), ∀ M ∈ ({U} : Family), L ≠ M → Disjoint L M := by
  intro L hl M hm ne
  rw [mem_singleton] at hl hm
  exact (ne (hl.trans hm.symm)).elim

private theorem star_five (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (f5 : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4) (q3 : count Q 4 = 3)
    (pa : (atRank (anchored Q F) 2).card ≤ 3)
    (e5 : (exterior Q F).card = 5) (pairs : ∀ L ∈ exterior Q F, L.card = 2)
    {x : Fin 13} (common : ∀ L ∈ exterior Q F, x ∈ L) : EFL13Completion.Colorable Q := by
  let E := exterior Q F
  let A := anchored Q F
  obtain ⟨U,ue⟩ := card_pos.mp (show 0 < E.card by rw [e5]; decide)
  let D := E.erase U
  have de : D ⊆ E := erase_subset _ _
  have dc : D.card = 4 := by rw [card_erase_of_mem ue,e5]
  have xo : x ∉ F := fun xf => disjoint_left.mp (mem_filter.mp ue).2 (common U ue) xf
  have w := pair_weight g hF f5 xo pairs
  rw [show star (exterior Q F) x = E from filter_true_of_mem common,e5] at w
  let T := rowRank A x 2
  let W := T.filter (fun L => ∃ z ∈ F, z ∈ L ∧ (star A z).card ≤ 4)
  have w2 : 2 ≤ W.card := by
    have b : (T \ W).card ≤ 1 := by
      apply card_le_one.mpr
      intro L hl M hm
      by_contra ne
      have ⟨lt,lw⟩ := mem_sdiff.mp hl
      have ⟨mt,mw⟩ := mem_sdiff.mp hm
      have ⟨la,lx⟩ := mem_filter.mp (mem_filter.mp lt).1
      have ⟨ma,mx⟩ := mem_filter.mp (mem_filter.mp mt).1
      obtain ⟨z,zl,zf⟩ := not_disjoint_iff.mp (mem_filter.mp la).2
      obtain ⟨u,um,uf⟩ := not_disjoint_iff.mp (mem_filter.mp ma).2
      have zu := anchor_distinct g la ma ne xo lx mx zf zl um
      have z5 : 5 ≤ (star A z).card := Nat.succ_le_of_lt (Nat.lt_of_not_ge (fun h => lw (mem_filter.mpr ⟨lt,z,zf,zl,h⟩)))
      have u5 : 5 ≤ (star A u).card := Nat.succ_le_of_lt (Nat.lt_of_not_ge (fun h => mw (mem_filter.mpr ⟨mt,u,uf,um,h⟩)))
      have b := distinct_high g hF f5 rk zf uf zu z5 u5
      omega
    rw [card_sdiff_of_subset (filter_subset _ _)] at b
    change T.card - W.card ≤ 1 at b
    change 5 ≤ 2 + T.card at w
    have le : W.card ≤ T.card := card_le_card (filter_subset _ _)
    omega
  apply remove_residual_pairs g hF f5 rk q3 (R := {U}) (D := D) (singleton_subset_iff.mpr ue) de singleton_reserve
  · intro L le
    by_cases eq : L = U
    · exact mem_union_left _ (mem_singleton.mpr eq)
    · exact mem_union_right _ (mem_erase.mpr ⟨eq,le⟩)
  intro H hs hc P pd ph
  have absent (L : Line) (lw : L ∈ W) : L ∉ H := by
    intro lh
    obtain ⟨lt,z,zf,zl,low⟩ := mem_filter.mp lw
    obtain ⟨lax,l2⟩ := mem_filter.mp lt
    obtain ⟨la,lx⟩ := mem_filter.mp lax
    have bound := anchor_degree g hF f5 la l2 zf zl lx xo de
    have st : (star D x).card ≤ 4 := (card_le_card (filter_subset _ _)).trans dc.le
    have m := card_le_card (neigh_mono hs L)
    have c := hc L lh
    change (star (anchored Q F) z).card ≤ 4 at low
    omega
  have meet : W ⊆ EFLCritical.neighbors (A ∪ D) P := by
    intro L lw
    have ⟨la,lx⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp lw).1).1
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_,mem_union_left _ la⟩,⟨x,mem_inter.mpr ⟨common P (de pd),lx⟩⟩⟩
    intro e
    exact disjoint_left.mp (m24_split_around Q F).2 la (e.symm ▸ de pd)
  exact peel_of_blockers g f5 de hs hc pd (pairs P (de pd)) ph absent meet (by omega)

theorem five_pairs (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (f5 : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4) (q3 : count Q 4 = 3)
    (pa : (atRank (anchored Q F) 2).card ≤ 3)
    (e5 : (exterior Q F).card = 5) (pairs : ∀ L ∈ exterior Q F, L.card = 2) :
    EFL13Completion.Colorable Q := by
  let E := exterior Q F
  have ro (U V : Line) (ue : U ∈ E) (ve : V ∈ E) (uv : Disjoint U V) :
      ({U,V} : Family).card = 2 := by
    refine card_pair (fun e => ?_)
    subst V
    have := pairs U ue
    simp [disjoint_self.mp uv] at this
  have run (U V : Line) (ue : U ∈ E) (ve : V ∈ E) (uv : Disjoint U V)
      (test : (∀ L ∈ E \ {U,V}, ∀ M ∈ E \ {U,V}, ¬ Disjoint L M) →
        ∃ x, 3 ≤ (star E x).card ∧ (star (E \ {U,V}) x).Nonempty) :
      EFL13Completion.Colorable Q := by
    have re : ({U,V} : Family) ⊆ E := insert_subset ue (singleton_subset_iff.mpr ve)
    have dc : (E \ {U,V}).card = 3 := by rw [card_sdiff_of_subset re,e5,ro U V ue ve uv]
    apply reserve_remainder g hF f5 rk q3 pa re sdiff_subset pairs dc.le _ (pair_reserve uv) test
    intro L le
    by_cases lr : L ∈ ({U,V} : Family)
    · exact mem_union_left _ lr
    · exact mem_union_right _ (mem_sdiff.mpr ⟨le,lr⟩)
  by_cases spare : ∃ U ∈ E, ∃ V ∈ E, Disjoint U V
  · obtain ⟨U,ue,V,ve,uv⟩ := spare
    let D := E \ {U,V}
    have re : ({U,V} : Family) ⊆ E := insert_subset ue (singleton_subset_iff.mpr ve)
    have dc : D.card = 3 := by rw [card_sdiff_of_subset re,e5,ro U V ue ve uv]
    by_cases clique : ∀ L ∈ D, ∀ M ∈ D, ¬ Disjoint L M
    · by_cases witness : ∃ x, 3 ≤ (star E x).card ∧ (star D x).Nonempty
      · exact run U V ue ve uv (fun _ => witness)
      have pos : D.Nonempty := card_pos.mp (by omega)
      rcases star_or_triangle pos (fun L ld => pairs L (mem_sdiff.mp ld).1) clique with common | tri
      · obtain ⟨x,starx⟩ := common
        have eq : star D x = D := filter_true_of_mem starx
        have s : star D x ⊆ star E x := fun L l => mem_filter.mpr
          ⟨(mem_sdiff.mp (mem_filter.mp l).1).1,(mem_filter.mp l).2⟩
        have b := card_le_card s
        rw [eq,dc] at b
        exact (witness ⟨x,b,eq.symm ▸ pos⟩).elim
      obtain ⟨x,y,z,xy,yz,zx,eq⟩ := tri
      have dx : ({x,y} : Line) ∈ D := by rw [eq]; simp
      have dy : ({y,z} : Line) ∈ D := by rw [eq]; simp
      have dz : ({x,z} : Line) ∈ D := by rw [eq]; simp
      have two (w : Fin 13) (L M : Line) (ld : L ∈ D) (md : M ∈ D) (wl : w ∈ L) (wm : w ∈ M)
          (ne : L ≠ M) : 2 ≤ (star D w).card :=
        one_lt_card.mpr ⟨L,mem_filter.mpr ⟨ld,wl⟩,M,mem_filter.mpr ⟨md,wm⟩,ne⟩
      have ax : 2 ≤ (star D x).card := two x _ _ dx dz (by simp) (by simp) (by
        intro e
        have b : y ∈ ({x,z} : Line) := e ▸ mem_insert_of_mem (mem_singleton_self _)
        simp [xy.symm,yz] at b)
      have ay : 2 ≤ (star D y).card := two y _ _ dx dy (by simp) (by simp) (by
        intro e
        have b : x ∈ ({y,z} : Line) := e ▸ mem_insert_self _ _
        simp [xy,zx.symm] at b)
      have az : 2 ≤ (star D z).card := two z _ _ dy dz (by simp) (by simp) (by
        intro e
        have b : y ∈ ({x,z} : Line) := e ▸ mem_insert_self _ _
        simp [xy.symm,yz] at b)
      have no (R : Line) (rr : R ∈ ({U,V} : Family)) (w : Fin 13) (b : 2 ≤ (star D w).card) : w ∉ R := by
        intro wr
        have incl : insert R (star D w) ⊆ star E w := by
          intro L l
          rcases mem_insert.mp l with rfl | l
          · exact mem_filter.mpr ⟨re rr,wr⟩
          · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp l).1).1,(mem_filter.mp l).2⟩
        have out : R ∉ star D w := fun r => (mem_sdiff.mp (mem_filter.mp r).1).2 rr
        have c := card_le_card incl
        rw [card_insert_of_notMem out] at c
        exact witness ⟨w,by omega, card_pos.mp (by omega)⟩
      have miss (R : Line) (rr : R ∈ ({U,V} : Family)) (L : Line) (ld : L ∈ D) : Disjoint R L := by
        apply disjoint_left.mpr
        intro w wr wl
        rw [eq] at ld
        simp only [mem_insert,mem_singleton] at ld
        rcases ld with rfl | rfl | rfl <;> simp only [mem_insert,mem_singleton] at wl
        all_goals rcases wl with rfl | rfl <;> first | exact no R rr _ ax wr | exact no R rr _ ay wr | exact no R rr _ az wr
      let S : Line := {x,y}
      let T : Line := {y,z}
      have se : S ∈ E := (mem_sdiff.mp dx).1
      have ud : Disjoint S V := (miss V (by simp) S dx).symm
      apply run S V se ve ud
      intro c
      have nuv : U ≠ V := by
        intro e
        subst V
        have := pairs U ue
        simp [disjoint_self.mp uv] at this
      have us : U ≠ S := fun e => (mem_sdiff.mp dx).2 (e ▸ mem_insert_self _ _)
      have tv : T ≠ V := fun e => (mem_sdiff.mp dy).2 (e ▸ mem_insert_of_mem (mem_singleton_self _))
      have ts : T ≠ S := by
        intro e
        have b : z ∈ S := e ▸ (show z ∈ T by simp [T])
        simp [S,zx,yz.symm] at b
      have uleft : U ∈ E \ {S,V} := mem_sdiff.mpr ⟨ue,by simp [us,nuv]⟩
      have tleft : T ∈ E \ {S,V} := mem_sdiff.mpr ⟨(mem_sdiff.mp dy).1,by simp [ts,tv]⟩
      exact (c U uleft T tleft (miss U (by simp) T dy)).elim
    · exact run U V ue ve uv (fun c => (clique c).elim)
  have non : E.Nonempty := card_pos.mp (by change 0 < (exterior Q F).card; omega)
  rcases star_or_triangle non pairs (fun L le M me h => spare ⟨L,le,M,me,h⟩) with h | h
  · obtain ⟨x,common⟩ := h
    exact star_five g hF f5 rk q3 pa e5 pairs common
  · obtain ⟨x,y,z,_,_,_,eq⟩ := h
    have c := card_insert_le ({x,y} : Line) ({{y,z},{x,z}} : Family)
    have d := card_insert_le ({y,z} : Line) ({{x,z}} : Family)
    rw [card_singleton] at d
    change E.card = 5 at e5
    rw [eq] at e5
    omega

end EFL13M26ThreeQuads
