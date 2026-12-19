module
public import EFL13.M26Three.Exterior26
@[expose] public section

namespace EFL13M26ThreeQuads
open Finset EFL13Geometry EFL13M25TwoQuads EFL13M26FiveQuads
variable {Q : Family} {F : Line} {D : Family}

theorem anchor_degree (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (f5 : F.card = 5)
    {L : Line} (la : L ∈ anchored Q F) (l2 : L.card = 2)
    {z x : Fin 13} (zf : z ∈ F) (zl : z ∈ L) (xl : x ∈ L) (xo : x ∉ F)
    (de : D ⊆ exterior Q F) :
    (EFLCritical.neighbors (anchored Q F ∪ D) L).card ≤
      ((star (anchored Q F) z).card-1) + 4 + (star D x).card := by
  let A := anchored Q F
  have b := EFLReserveRows.anchored_neighbors (H := A ∪ D) g hF f5 (fun L hL => mem_left hL)
      (fun L hL => (mem_filter.mp hL).2) la zf zl
  have incl : EFLCritical.neighbors (A ∪ D) L \ A ⊆ star D x := by
    intro M hm
    obtain ⟨mn,ma⟩ := mem_sdiff.mp hm
    obtain ⟨mm,y,hy⟩ := mem_filter.mp mn
    have md := (mem_union.mp (mem_erase.mp mm).2).resolve_left ma
    have yz := mem_inter.mp hy
    have ne : z ≠ x := fun e => xo (e ▸ zf)
    have eq := EFLLeeg15.eq_pair_of_card l2 ne zl xl
    rw [eq,mem_insert,mem_singleton] at yz
    have yx := yz.1.resolve_left (fun e => disjoint_left.mp (mem_filter.mp (de md)).2 yz.2 (e.symm ▸ zf))
    exact mem_filter.mpr ⟨md,yx ▸ yz.2⟩
  have c := card_le_card incl
  change _ ≤ (star A z).card - 1 + 4*(L.card-1) + (EFLCritical.neighbors (A ∪ D) L \ A).card at b
  change (EFLCritical.neighbors (A ∪ D) L).card ≤ (star A z).card - 1 + 4 + (star D x).card
  omega

theorem row_pairs_lower (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (f5 : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4) {z : Fin 13} (zf : z ∈ F) :
    2*(star (anchored Q F) z).card ≤ 8 + (rowRank (anchored Q F) z 2).card := by
  have ⟨a,b⟩ := m24_row_arithmetic g hF f5 rk zf
  change (star (anchored Q F) z).card = (rowRank (anchored Q F) z 2).card +
    (rowRank (anchored Q F) z 3).card + (rowRank (anchored Q F) z 4).card at a
  change (rowRank (anchored Q F) z 2).card + 2*(rowRank (anchored Q F) z 3).card +
    3*(rowRank (anchored Q F) z 4).card = 8 at b
  omega

theorem row_pairs_bound (x : Fin 13) :
    (rowRank (anchored Q F) x 2).card ≤ (atRank (anchored Q F) 2).card := by
  apply card_le_card
  intro L l
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp l).1).1,(mem_filter.mp l).2⟩

theorem peel_of_blockers (g : EFLLeeg15.Lineair Q) (f5 : F.card = 5)
    (de : D ⊆ exterior Q F) {H : Family} (sub : H ⊆ anchored Q F ∪ D)
    (crit : ∀ L ∈ H, 12 ≤ (EFLCritical.neighbors H L).card)
    {P : Line} (pd : P ∈ D) (p2 : P.card = 2) (ph : P ∈ H)
    {W : Family} (absent : ∀ L ∈ W, L ∉ H) (meet : W ⊆ EFLCritical.neighbors (anchored Q F ∪ D) P)
    (cost : D.card ≤ W.card+2) : False := by
  have inc : EFLCritical.neighbors H P ⊆ EFLCritical.neighbors (anchored Q F ∪ D) P \ W := by
    intro L ln
    exact mem_sdiff.mpr ⟨neigh_mono sub P ln,fun lw => absent L lw (mem_erase.mp (mem_filter.mp ln).1).2⟩
  have le := card_le_card inc
  rw [card_sdiff_of_subset meet] at le
  have b := exterior_pair_bound26 g f5 de pd p2
  have c := crit P ph
  have d := card_le_card meet
  omega

theorem remove_residual_pairs (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (f5 : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4) (q3 : count Q 4 = 3)
    {R : Family} (re : R ⊆ exterior Q F) (_de : D ⊆ exterior Q F)
    (sep : ∀ L ∈ R, ∀ M ∈ R, L ≠ M → Disjoint L M)
    (part : exterior Q F ⊆ R ∪ D)
    (peel : ∀ H ⊆ anchored Q F ∪ D, (∀ L ∈ H, 12 ≤ (EFLCritical.neighbors H L).card) →
      ∀ P ∈ D, P ∉ H) : EFL13Completion.Colorable Q := by
  have c := EFLAnchorOneOutside.color (C := ∅) g hF f5 (rank_budget f5 rk q3)
    (empty_subset _) (by simp) (by simp)
  have ca : EFLCritical.Colorable (anchored Q F) 12 := by simpa using c
  have cg : EFLCritical.Colorable (anchored Q F ∪ D) 12 := by
    by_contra bad
    obtain ⟨H,hs,badH,_,crit⟩ := EFLCritical.critical_core _ bad
    apply badH (EFLCritical.restrict ?_ ca)
    intro L hl
    exact (mem_union.mp (hs hl)).resolve_right (fun ld => peel H hs crit L ld hl)
  have full := reserve_colour cg (reserved R re sep)
  apply convert26
  apply EFLCritical.restrict _ full
  intro L hl
  by_cases e : L = F
  · subst L
    exact mem_union_right _ (mem_insert_self _ _)
  have h : L ∈ anchored Q F ∪ exterior Q F := by
    rw [(m24_split_around Q F).1]
    exact mem_erase.mpr ⟨e,hl⟩
  rcases mem_union.mp h with la | le
  · exact mem_union_left _ (mem_union_left _ la)
  · rcases mem_union.mp (part le) with lr | ld
    · exact mem_union_right _ (mem_insert_of_mem lr)
    · exact mem_union_left _ (mem_union_right _ ld)

theorem residual_card_three (g : EFLLeeg15.Lineair Q) (f5 : F.card = 5)
    (de : D ⊆ exterior Q F) (pairs : ∀ P ∈ D, P.card = 2) (few : D.card ≤ 3)
    {H : Family} (hs : H ⊆ anchored Q F ∪ D)
    (crit : ∀ L ∈ H, 12 ≤ (EFLCritical.neighbors H L).card) {P : Line} (pd : P ∈ D) (ph : P ∈ H) :
    D.card = 3 ∧ D ⊆ H ∧ (∀ L ∈ D, ∀ M ∈ D, ¬ Disjoint L M) := by
  have peel (L : Line) (ld : L ∈ D) (lh : L ∈ H) :
      12 ≤ 10 + (((EFLCritical.neighbors H L) ∩ D).card) := by
    let B := EFLCritical.neighbors H L ∩ D
    have cap : (EFLCritical.neighbors H L).card ≤ 10 + B.card := by
      have incl : EFLCritical.neighbors H L ⊆ L.biUnion (star (anchored Q F)) ∪ B := by
        intro M hm
        obtain ⟨he,z,hz⟩ := mem_filter.mp hm
        obtain ⟨ne,mh⟩ := mem_erase.mp he
        obtain ⟨zl,zm⟩ := mem_inter.mp hz
        rcases mem_union.mp (hs mh) with a | d
        · exact mem_union_left _ (mem_biUnion.mpr ⟨z,zl,mem_filter.mpr ⟨a,zm⟩⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hm,d⟩)
      have each (x : Fin 13) (hx : x ∈ L) : (star (anchored Q F) x).card ≤ 5 := by
        have out : x ∉ F := fun h => disjoint_left.mp (mem_filter.mp (de ld)).2 hx h
        have b := EFLReserveRows.row_outside g
          (fun N hN => (mem_erase.mp (mem_left hN)).2) (fun N hN => (mem_filter.mp hN).2) out
        rwa [f5] at b
      have rows := (card_biUnion_le (s := L) (t := star (anchored Q F))).trans (sum_le_sum each)
      rw [sum_const,pairs L ld] at rows
      change _ ≤ 10 at rows
      exact ((card_le_card incl).trans (card_union_le _ _)).trans (Nat.add_le_add_right rows _)
    exact (crit L lh).trans cap
  have exhaust (L : Line) (ld : L ∈ D) (lh : L ∈ H) : EFLCritical.neighbors H L ∩ D = D.erase L := by
    have s : EFLCritical.neighbors H L ∩ D ⊆ D.erase L := by
      intro M m
      obtain ⟨mn,md⟩ := mem_inter.mp m
      exact mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp mn).1).1,md⟩
    have x := peel L ld lh
    apply eq_of_subset_of_card_le s
    rw [card_erase_of_mem ld]
    omega
  have px := exhaust P pd ph
  have allH : D ⊆ H := by
    intro M md
    by_cases eq : M = P
    · exact eq ▸ ph
    · have h : M ∈ EFLCritical.neighbors H P ∩ D := by rw [px]; exact mem_erase.mpr ⟨eq,md⟩
      exact (mem_erase.mp (mem_filter.mp (mem_inter.mp h).1).1).2
  have c := peel P pd ph
  rw [px,card_erase_of_mem pd] at c
  refine ⟨by omega, allH,?_⟩
  intro L ld M md dis
  by_cases eq : M=L
  · subst M
    have n : L = ∅ := disjoint_self.mp dis
    have r := pairs L ld
    simp [n] at r
  · have hm : M ∈ EFLCritical.neighbors H L ∩ D := by
      rw [exhaust L ld (allH ld)]
      exact mem_erase.mpr ⟨eq,md⟩
    obtain ⟨x,hx⟩ := (mem_filter.mp (mem_inter.mp hm).1).2
    exact disjoint_left.mp dis (mem_inter.mp hx).1 (mem_inter.mp hx).2

end EFL13M26ThreeQuads
