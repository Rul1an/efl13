module
public import EFL13.M26Three.PairPeel26
@[expose] public section

namespace EFL13M26ThreeQuads
open Finset EFL13Geometry EFL13M25TwoQuads EFL13M26FiveQuads
variable {Q : Family} {F : Line} {D : Family}

theorem distinct_high (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (f5 : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4) {u v : Fin 13}
    (uf : u ∈ F) (vf : v ∈ F) (ne : u ≠ v) {k : Nat}
    (hu : k ≤ (star (anchored Q F) u).card) (hv : k ≤ (star (anchored Q F) v).card) :
    4*k ≤ 16 + (atRank (anchored Q F) 2).card := by
  let A := anchored Q F
  have h : ({u,v} : Line) ⊆ F := insert_subset uf (singleton_subset_iff.mpr vf)
  have b := sum_le_sum_of_subset_of_nonneg h (f := fun z => (rowRank A z 2).card) (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using ne),sum_singleton,show (∑ z ∈ F,(rowRank A z 2).card) =
      (atRank A 2).card from anchored_rank_sum g.linear hF 2] at b
  have a := row_pairs_lower g hF f5 rk uf
  have c := row_pairs_lower g hF f5 rk vf
  dsimp [A] at b
  omega

theorem weight_at_least (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (f5 : F.card = 5)
    {x : Fin 13} (xo : x ∉ F) (de : D ⊆ exterior Q F) (pairs : ∀ L ∈ D, L.card = 2)
    {T : Line} (te : T ∈ exterior Q F) (tx : x ∈ T) (t3 : T.card = 3) :
    (star D x).card ≤ (rowRank (anchored Q F) x 2).card := by
  have nx : T ∉ star D x := by
    intro ht
    have := pairs T (mem_filter.mp ht).1
    omega
  have incl : insert T (star D x) ⊆ star (exterior Q F) x := by
    intro L hl
    rcases mem_insert.mp hl with rfl | lm
    · exact mem_filter.mpr ⟨te,tx⟩
    · exact mem_filter.mpr ⟨de (mem_filter.mp lm).1,(mem_filter.mp lm).2⟩
  have s := sum_le_sum_of_subset_of_nonneg incl
    (f := fun L : Line => L.card - 1) (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert nx,t3,sum_congr rfl (fun L hl => by rw [pairs L (mem_filter.mp hl).1]),sum_const] at s
  simp only [nsmul_eq_mul,Nat.cast_id] at s
  have b := exterior_point g hF f5 xo
  omega

theorem anchor_distinct (g : EFLLeeg15.Lineair Q)
    {L M : Line} (la : L ∈ anchored Q F) (ma : M ∈ anchored Q F) (ne : L ≠ M)
    {x u v : Fin 13} (xo : x ∉ F) (lx : x ∈ L) (mx : x ∈ M)
    (uf : u ∈ F) (lu : u ∈ L) (mv : v ∈ M) : u ≠ v := by
  intro eq
  subst v
  exact ne (EFLLeeg15.uniekL g (mem_erase.mp (mem_left la)).2 (mem_erase.mp (mem_left ma)).2
    (show u ≠ x from fun e => xo (e ▸ uf)) lu lx mv mx)

theorem triple_three_pairs (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (f5 : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4)
    (pa : (atRank (anchored Q F) 2).card ≤ 5) (q3 : count Q 4 = 3)
    {T : Line} (te : T ∈ exterior Q F) (t3 : T.card = 3)
    (de : D ⊆ exterior Q F) (pairs : ∀ L ∈ D, L.card = 2) (few : D.card ≤ 3)
    (part : exterior Q F ⊆ {T} ∪ D) : EFL13Completion.Colorable Q := by
  by_cases spare : ∃ P ∈ D, Disjoint T P
  · obtain ⟨P,pd,dp⟩ := spare
    let B := D.erase P
    have be : B ⊆ exterior Q F := (erase_subset _ _).trans de
    have bs : B.card ≤ 2 := by rw [card_erase_of_mem pd]; omega
    apply remove_residual_pairs g hF f5 rk q3 (R := {T,P}) (D := B)
      (insert_subset te (singleton_subset_iff.mpr (de pd))) be
    · intro L hl M hm nm
      simp only [mem_insert,mem_singleton] at hl hm
      rcases hl with rfl | rfl <;> rcases hm with rfl | rfl
      · exact (nm rfl).elim
      · exact dp
      · exact dp.symm
      · exact (nm rfl).elim
    · intro L le
      rcases mem_union.mp (part le) with t | d
      · exact mem_union_left _ (mem_insert.mpr (Or.inl (mem_singleton.mp t)) )
      · by_cases eq : L = P
        · exact mem_union_left _ (mem_insert_of_mem (mem_singleton.mpr eq))
        · exact mem_union_right _ (mem_erase.mpr ⟨eq,d⟩)
    · intro H hs hc L lb lh
      have c := exterior_pair_bound26 g f5 be lb (pairs L (mem_erase.mp lb).2)
      have m := card_le_card (neigh_mono hs L)
      have h := hc L lh
      omega
  apply remove_residual_pairs g hF f5 rk q3 (R := {T}) (D := D) (singleton_subset_iff.mpr te) de
  · intro L hl M hm ne
    rw [mem_singleton] at hl hm
    exact (ne (hl.trans hm.symm)).elim
  · exact part
  intro H hs hc P pd ph
  obtain ⟨_,allH,_⟩ := residual_card_three g f5 de pairs few hs hc pd ph
  obtain ⟨x,xt,xp⟩ := not_disjoint_iff.mp (fun h => spare ⟨P,pd,h⟩)
  have xo : x ∉ F := fun xf => disjoint_left.mp (mem_filter.mp te).2 xt xf
  have lower := weight_at_least g hF f5 xo de pairs te xt t3
  have dp : 0 < (star D x).card := card_pos.mpr ⟨P,mem_filter.mpr ⟨pd,xp⟩⟩
  let A := anchored Q F
  have le : (star D x).card ≤ 3 := (card_le_card (filter_subset _ _)).trans few
  have absent (L : Line) (hl : L ∈ rowRank A x 2) (z : Fin 13) (zl : z ∈ L) (zf : z ∈ F)
      (low : (star A z).card - 1 + 4 + (star D x).card ≤ 11) : False := by
    obtain ⟨a,l2⟩ := mem_filter.mp hl
    obtain ⟨la,lx⟩ := mem_filter.mp a
    have bound := anchor_degree g hF f5 la l2 zf zl lx xo de
    have notH : L ∉ H := by
      intro lh
      have m := card_le_card (neigh_mono hs L)
      have c := hc L lh
      apply (show ¬ 12 ≤ 11 by decide)
      exact c.trans (m.trans (bound.trans low))
    have meets : ({L} : Family) ⊆ EFLCritical.neighbors (A ∪ D) P := by
      apply singleton_subset_iff.mpr
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_,mem_union_left _ la⟩,⟨x,mem_inter.mpr ⟨xp,lx⟩⟩⟩
      intro e
      exact disjoint_left.mp (m24_split_around Q F).2 la (e.symm ▸ de pd)
    exact peel_of_blockers g f5 de hs hc pd (pairs P pd) ph (fun M m => (mem_singleton.mp m).symm ▸ notH)
      meets (by simpa using few)
  by_cases small : (star D x).card ≤ 2
  · obtain ⟨L,hl⟩ := card_pos.mp (show 0 < (rowRank A x 2).card by exact dp.trans_le lower)
    obtain ⟨z,zl,zf⟩ := not_disjoint_iff.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hl).1).1).2
    have r := row_pairs_lower g hF f5 rk zf
    have b := (row_pairs_bound (Q := Q) (F := F) z).trans pa
    change 2*(star A z).card ≤ 8 + (rowRank A z 2).card at r
    change (rowRank A z 2).card ≤ 5 at b
    exact absent L hl z zl zf (by omega)
  · obtain ⟨L,hl,M,hm,ne⟩ := one_lt_card.mp (show 1 < (rowRank A x 2).card by
      change _ ≤ (rowRank A x 2).card at lower
      omega)
    have ⟨la,lx⟩ := mem_filter.mp (mem_filter.mp hl).1
    have ⟨ma,mx⟩ := mem_filter.mp (mem_filter.mp hm).1
    obtain ⟨z,zl,zf⟩ := not_disjoint_iff.mp (mem_filter.mp la).2
    obtain ⟨w,wm,wf⟩ := not_disjoint_iff.mp (mem_filter.mp ma).2
    have zw := anchor_distinct g la ma ne xo lx mx zf zl wm
    by_cases hz : (star A z).card ≤ 5
    · exact absent L hl z zl zf (by omega)
    by_cases hw : (star A w).card ≤ 5
    · exact absent M hm w wm wf (by omega)
    have hz' : 6 ≤ (star (anchored Q F) z).card := by exact Nat.succ_le_of_lt (Nat.lt_of_not_ge hz)
    have hw' : 6 ≤ (star (anchored Q F) w).card := by exact Nat.succ_le_of_lt (Nat.lt_of_not_ge hw)
    have b := distinct_high g hF f5 rk zf wf zw hz' hw'
    omega

end EFL13M26ThreeQuads
