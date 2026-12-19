module
public import EFL13.CyclicCounts
@[expose] public section

namespace SixCyclic
open Finset Six

def kept (X : Line) (F Z : Fam) := (ordinary X F \ Z) ∪ triples X F

private theorem ordinary_stage {X : Line} {F Z H : Fam}
    (sub : H ⊆ F \ Z) (core : kept X F Z ⊆ H) :
    ordinary X H = ordinary X F \ Z := by
  apply Subset.antisymm
  · have h := filter_subset_filter (fun L => L ⊆ X) sub
    rw [← SixCaps.ordinary_sdiff]
    exact h
  · intro L h
    have inH := core (mem_union_left (triples X F) h)
    exact mem_filter.mpr ⟨inH,(mem_filter.mp (mem_sdiff.mp h).1).2⟩

private theorem pair_conflicts {H : Fam} {a x : P} (ax : a ≠ x) (hL : ({a,x} : Line) ∈ H) :
    (neighbours H {a,x}).card ≤
      ((star H a).card - 1) + ((star H x).card - 1) := by
  have bound := neighbour_sum hL
  simpa [ax] using bound

private theorem pair_shape {X : Line} {F : Fam} (g : Good X F)
    {a x : P} (ha : a ∉ X) (hx : x ∈ X) {L : Line}
    (hL : L ∈ F) (al : a ∈ L) (xl : x ∈ L) (w : width X L = 1) : L = {a,x} := by
  have low : ({a,x} : Line) ⊆ L := insert_subset al (singleton_subset_iff.mpr xl)
  have size := card_sdiff_add_card_inter L X
  have cap := g.inside L hL
  have ax : a ≠ x := fun e => ha (e.symm ▸ hx)
  unfold width at w
  exact (eq_of_subset_of_card_le low (by simp [ax]; omega)).symm

theorem row_triples_bound {X : Line} {F : Fam} (geom : Geometry X F) {a : P}
    (ha : a ∉ X) : (star (triples X F) a).card ≤ 3 := by
  have sub : triples X F ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
  have w := row_measure geom sub ha
  have eq : ∑ L ∈ star (triples X F) a, width X L = (star (triples X F) a).card * 2 := by
    calc
      _ = ∑ _L ∈ star (triples X F) a, (2 : ℕ) :=
        sum_congr rfl (fun L hL => (mem_filter.mp (mem_filter.mp hL).1).2)
      _ = _ := by simp
  rw [eq] at w
  omega

private theorem triples_cannot_cover_row {X : Line} {F : Fam} (geom : Geometry X F) {a : P}
    (ha : a ∉ X) (cover : ∀ x ∈ X, ∃ L ∈ star (triples X F) a, x ∈ L) : False := by
  let S := star (triples X F) a
  let t (L : Line) := L ∩ X
  have sub : X ⊆ S.biUnion t := by
    intro x hx
    obtain ⟨L,hL,xl⟩ := cover x hx
    exact mem_biUnion.mpr ⟨L,hL,mem_inter.mpr ⟨xl,hx⟩⟩
  have le := (card_le_card sub).trans card_biUnion_le
  have eq : ∑ L ∈ S, (t L).card = S.card * 2 := by
    calc
      _ = ∑ _L ∈ S, (2 : ℕ) := sum_congr rfl (fun L hL => (mem_filter.mp (mem_filter.mp hL).1).2)
      _ = _ := by simp
  rw [geom.seven,eq] at le
  have cap : S.card ≤ 3 := row_triples_bound geom ha
  omega

/-- While any cross pair remains, one has at most eleven conflicts.
Ordinary lines and anchored triples may be kept throughout this stage. -/
theorem cross_step {X : Line} {F Z H : Fam} {v : P} (geom : Geometry X F) (vX : v ∈ X)
    (degree : ∀ x ∈ X, (star (ordinary X F \ Z) x).card = if x = v then 2 else 1)
    (sub : H ⊆ F \ Z) (core : kept X F Z ⊆ H)
    (existsCross : ∃ L ∈ H, L ∈ crossPairs X F) :
    ∃ L ∈ H, L ∈ crossPairs X F ∧ (neighbours H L).card ≤ 11 := by
  classical
  have subF : H ⊆ F := sub.trans sdiff_subset
  have oEq := ordinary_stage sub core
  have keepT : triples X F ⊆ H := fun L h => core (mem_union_right _ h)
  by_contra! no
  have full (a x : P) (ha : a ∉ X) (hx : x ∈ X) (hne : x ≠ v) (pair : ({a,x} : Line) ∈ H) :
      (star H a).card = 7 ∧ (star (anchored X H) x).card = 6 := by
    have ax : a ≠ x := fun e => ha (e.symm ▸ hx)
    have bad := no _ pair (cross_mem ha hx (subF pair))
    have cap := pair_conflicts ax pair
    have row := row_bound geom subF ha
    have col := col_bound geom subF hx
    have ord := degree x hx
    rw [ite_eq_right hne] at ord
    have mul := star_split X H x
    rw [oEq,ord] at mul
    omega
  by_cases someLow : ∃ a ∉ X, ∃ x ∈ X, x ≠ v ∧ ({a,x} : Line) ∈ H
  · obtain ⟨a,ha,x,hx,xv,pair⟩ := someLow
    have row := (full a x ha hx xv pair).1
    have intact (y) (hy : y ∈ X) (yv : y ≠ v) : (star (anchored X H) y).card = 6 :=
      (full a y ha hy yv (row_full geom subF ha row y hy)).2

    obtain ⟨T,ht⟩ := card_pos.mp (show 0 < (star (triples X F) v).card by rw [triple_degree geom vX]; decide)
    obtain ⟨hT,vt⟩ := mem_filter.mp ht
    have anchor := anchored_one geom.good (mem_filter.mp hT).1
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (T \ X).card by omega)
    obtain ⟨bt,bX⟩ := mem_sdiff.mp hb
    have short := row_with_triple geom subF bX hT bt (keepT hT)
    apply triples_cannot_cover_row geom bX
    intro y hy
    by_cases yv : y = v
    · exact ⟨T,mem_filter.mpr ⟨hT,bt⟩,yv.symm ▸ vt⟩
    obtain ⟨L,hL,bl,yl⟩ := geom.cross_cover b bX y hy
    have anch : L ∈ anchored X F := mem_filter.mpr ⟨hL,fun hs => bX (hs bl)⟩
    have present : L ∈ H := by
      by_contra miss
      have col := column_loses geom subF hy anch yl miss
      have := intact y hy yv
      omega
    have wid := geom.width_bound L anch
    have low := width_pos geom.good hL
    rcases (show width X L = 1 ∨ width X L = 2 by omega) with w | w
    · have eq := pair_shape geom.good bX hy hL bl yl w
      have long := (full b y bX hy yv (eq ▸ present)).1
      omega
    · exact ⟨L,mem_filter.mpr ⟨mem_filter.mpr ⟨anch,w⟩,bl⟩,yl⟩
  · obtain ⟨L,hL,hc⟩ := existsCross
    obtain ⟨a,ha,x,hx,rfl⟩ := cross_label geom.good hc
    have xv : x = v := by
      by_contra h
      exact someLow ⟨a,ha,x,hx,h,hL⟩
    have rowSub : star H a ⊆ star (triples X F) a ∪ {{a,v}} := by
      intro M mH
      obtain ⟨mh,am⟩ := mem_filter.mp mH
      have mf := subF mh
      have anch : M ∈ anchored X F := mem_filter.mpr ⟨mf,fun hs => ha (hs am)⟩
      have low := width_pos geom.good mf
      have wid := geom.width_bound M anch
      rcases (show width X M = 1 ∨ width X M = 2 by omega) with w | w
      · obtain ⟨b,bX,y,yX,eq⟩ := cross_label geom.good (mem_filter.mpr ⟨anch,w⟩)
        have ab : a = b := by
          rw [eq] at am
          rcases (show a = b ∨ a = y by simpa using am) with eq | eq
          · exact eq
          · exact (ha (eq.symm ▸ yX)).elim
        have yv : y = v := by
          by_contra h
          exact someLow ⟨b,bX,y,yX,h,eq ▸ mh⟩
        exact mem_union_right _ (mem_singleton.mpr (by rw [eq,ab,yv]))
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨anch,w⟩,am⟩)
    have row := (card_le_card rowSub).trans (card_union_le _ _)
    have tris := row_triples_bound geom ha
    have short : (star H a).card ≤ 4 := by simp only [card_singleton] at row; omega
    have col := col_bound geom subF hx
    have ord := degree x hx
    rw [ite_eq_left xv] at ord
    have mix := star_split X H x
    rw [oEq,ord] at mix
    have bad := no _ hL hc
    have ax : a ≠ x := fun e => ha (e.symm ▸ hx)
    have cap := pair_conflicts ax hL
    omega

end SixCyclic
