module
public import EFL13.Rank5Local.MonotoneCore
public import EFL13.Rank5Local.SupplyCuts
public import EFL13.Rank5Local.PartialHall
@[expose] public section

namespace EFLSupplyReserve
open Finset LL EFL13Rank5

abbrev hy (F : Finset Line) (L : Line) (u v : P) :=
  (Hp F L).filter (fun M => M ≠ L ∧ u ∉ M ∧ v ∉ M)
abbrev az (F : Finset Line) (L : Line) (u v : P) :=
  L.filter (fun a => (a,u) ∈ E F L ∨ (a,v) ∈ E F L)

def base (F : Finset Line) (L : Line) (u v a : P) (cY : Line → Fin 6) :=
  (((thru (Anc F L) a).filter (fun M => u ∉ M ∧ v ∉ M)).image cY)

def available (H : Finset Line) (cY : Line → Fin 6) (reserved : P → Finset (Fin 6)) (e : P × P) :=
  reserved e.1 \ ((H.filter (fun M => e.1 ∈ M ∨ e.2 ∈ M)).image cY)

abbrev extraAt (D : Finset (P × P)) (a : P) (k : P × P → Fin 6) :=
  (D.filter (fun e => e.1 = a)).image k

/-- Sufficient local conditions on uncoloured extra pairs and reserved row palettes.
The point and anchor demands on the chosen pairs can be checked before computing their colours. -/
theorem supply {F : Finset Line} {L : Line} {u v : P}
    (cY : Line → Fin 6) (D : Finset (P × P)) (reserved : P → Finset (Fin 6))
    (old : ∀ a ∈ az F L u v, base F L u v a cY ⊆ reserved a)
    (row : ∀ a ∈ az F L u v, (reserved a).card ≤ 3)
    (col : ∀ c, ((az F L u v).filter (c ∈ reserved ·)).card ≤ 3)
    (lists : ∀ e ∈ D, max (BKW.degL D e.1) (BKW.degR D e.2) ≤
      (available (hy F L u v) cY reserved e).card) :
    ∃ k : P × P → Fin 6,
      (∀ e ∈ D, ∀ f ∈ D, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → k e ≠ k f) ∧
      (∀ e ∈ D, ∀ M ∈ hy F L u v, (e.1 ∈ M ∨ e.2 ∈ M) → cY M ≠ k e) ∧
      (∀ a ∈ az F L u v, (base F L u v a cY ∪ extraAt D a k).card ≤ 3) ∧
      (∀ c : Fin 6, ((az F L u v).filter (fun a => c ∈ base F L u v a cY ∪ extraAt D a k)).card ≤ 3) := by
  obtain ⟨k,mem,proper⟩ := BKW.list_edge_colouring D (available (hy F L u v) cY reserved) lists
  have within (a) (ha : a ∈ az F L u v) : base F L u v a cY ∪ extraAt D a k ⊆ reserved a := by
    apply union_subset (old a ha)
    intro c hc
    obtain ⟨e,he,rfl⟩ := mem_image.mp hc
    obtain ⟨hd,hrow⟩ := mem_filter.mp he
    simpa [← hrow] using (mem_sdiff.mp (mem e hd)).1
  refine ⟨k,proper,?_,fun a ha => (card_le_card (within a ha)).trans (row a ha),?_⟩
  · intro e he M hm hit eq
    exact (mem_sdiff.mp (mem e he)).2 (mem_image.mpr ⟨M,mem_filter.mpr ⟨hm,hit⟩,eq⟩)
  · intro c
    apply LE.le.trans _ (col c)
    apply card_le_card
    intro a ha
    obtain ⟨hz,hc⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hz,within a hz hc⟩


/-- Construct the set of extra pairs and its colours, with prescribed degrees on both sides.
Blocked tickets count unused allowed cells at each exterior point. -/
theorem simultaneous {I J : Type*} [Fintype I] [Fintype J] {F : Finset Line} {L : Line} {u v : P}
    (cY : Line → Fin 6) (allowed : Finset (P × P)) (reserved : P → Finset (Fin 6))
    (row : I → P) (block : J → P) (demandY : P → Nat)
    (balance : Fintype.card I + Fintype.card J = allowed.card)
    (points : ∀ y, demandY y + EFLSupplyHall.multiplicity block y = BKW.degR allowed y)
    (cuts : ∀ a b : Finset P, ((univ : Finset I).filter (row · ∈ a)).card +
      ((univ : Finset J).filter (block · ∈ b)).card ≤
      (allowed.filter (fun e => e.1 ∈ a ∨ e.2 ∈ b)).card)
    (old : ∀ a ∈ az F L u v, base F L u v a cY ⊆ reserved a)
    (rowcap : ∀ a ∈ az F L u v, (reserved a).card ≤ 3)
    (colcap : ∀ c, ((az F L u v).filter (c ∈ reserved ·)).card ≤ 3)
    (lists : ∀ e ∈ allowed, max (EFLSupplyHall.multiplicity row e.1) (demandY e.2) ≤
      (available (hy F L u v) cY reserved e).card) :
    ∃ D ⊆ allowed, ∃ k : P × P → Fin 6,
      (∀ a, BKW.degL D a = EFLSupplyHall.multiplicity row a) ∧
      (∀ y, BKW.degR D y = demandY y) ∧
      (∀ e ∈ D, ∀ f ∈ D, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → k e ≠ k f) ∧
      (∀ e ∈ D, ∀ M ∈ hy F L u v, (e.1 ∈ M ∨ e.2 ∈ M) → cY M ≠ k e) ∧
      (∀ a ∈ az F L u v, (base F L u v a cY ∪ extraAt D a k).card ≤ 3) ∧
      (∀ c : Fin 6, ((az F L u v).filter (fun a => c ∈ base F L u v a cY ∪ extraAt D a k)).card ≤ 3) := by
  obtain ⟨D, sub, left, right⟩ := EFLSupplyHall.select_cells allowed row block balance cuts
  have ry (y : P) : BKW.degR D y = demandY y :=
    Nat.add_right_cancel ((right y).trans (points y).symm)
  obtain ⟨k,proper,mixed,da,dc⟩ := supply cY D reserved old rowcap colcap
    (fun e he => by simpa only [show BKW.degL D e.1 = _ from left e.1,ry] using lists e (sub he))
  exact ⟨D,sub,k,left,ry,proper,mixed,da,dc⟩

/-- Global application of the simultaneous selection and colour criterion. -/
theorem colorable_of_cuts {I J : Type*} [Fintype I] [Fintype J] {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h5 : L.card = 5)
    (hmax : ∀ M ∈ F, M.card ≤ 5)
    (hfq : (countL F 5 = 1 ∧ countL F 4 ≤ 4) ∨ (countL F 5 = 2 ∧ countL F 4 = 0))
    {z₁ z₂ : P} (hz₁ : z₁ ∉ L) (hz₂ : z₂ ∉ L) (hzne : z₁ ≠ z₂)
    (cY : Line → Fin 6)
    (hHY_proper : ∀ M ∈ (Hp F L).filter (fun M => M ≠ L ∧ z₁ ∉ M ∧ z₂ ∉ M),
      ∀ N ∈ (Hp F L).filter (fun M => M ≠ L ∧ z₁ ∉ M ∧ z₂ ∉ M),
      M ≠ N → ¬ Disjoint M N → cY M ≠ cY N)
    (M₀ : Finset Line)
    (hM₀_sub : M₀ ⊆ (Hp F L).filter (fun M => M ≠ L ∧ (z₁ ∈ M ∨ z₂ ∈ M)))
    (hM₀_out : ∀ M ∈ M₀, M ∈ Out F L)
    (hM₀_disj : ∀ M ∈ M₀, ∀ N ∈ M₀, M ≠ N → Disjoint M N)
    (hM₀_cap : ∀ L₁₂ ∈ F, z₁ ∈ L₁₂ → z₂ ∈ L₁₂ →
      let C := if L₁₂ ∈ M₀ then 6 else 5
      ((thru (Hp F L) z₁).erase L₁₂ \ M₀).card ≤ C ∧
      ((thru (Hp F L) z₂).erase L₁₂ \ M₀).card ≤ C)
    (allowed : Finset (P × P)) (reserved : P → Finset (Fin 6))
    (row : I → P) (block : J → P) (demandY : P → Nat)
    (legal : allowed ⊆ (E F L).filter (fun e => e.2 ≠ z₁ ∧ e.2 ≠ z₂))
    (balance : Fintype.card I + Fintype.card J = allowed.card)
    (points : ∀ y, demandY y + EFLSupplyHall.multiplicity block y = BKW.degR allowed y)
    (cuts : ∀ a b : Finset P, ((univ : Finset I).filter (row · ∈ a)).card +
      ((univ : Finset J).filter (block · ∈ b)).card ≤
      (allowed.filter (fun e => e.1 ∈ a ∨ e.2 ∈ b)).card)
    (old : ∀ a ∈ az F L z₁ z₂, base F L z₁ z₂ a cY ⊆ reserved a)
    (rowcap : ∀ a ∈ az F L z₁ z₂, (reserved a).card ≤ 3)
    (colcap : ∀ c, ((az F L z₁ z₂).filter (c ∈ reserved ·)).card ≤ 3)
    (lists : ∀ e ∈ allowed, max (EFLSupplyHall.multiplicity row e.1) (demandY e.2) ≤
      (available (hy F L z₁ z₂) cY reserved e).card)
    (hLR : ∀ e ∈ (E F L).filter (fun e => e.2 ≠ z₁ ∧ e.2 ≠ z₂),
      let a := e.1
      let y := e.2
      let r1 := ((thru (Anc F L) a).filter (fun M => z₁ ∉ M ∧ z₂ ∉ M)).card
      let pZ := ((E F L).filter (fun f => f.1 = a ∧ (f.2 = z₁ ∨ f.2 = z₂))).card
      let exA := EFLSupplyHall.multiplicity row a
      let dY := ((thru (Hp F L) y).filter (fun M => M ≠ L ∧ z₁ ∉ M ∧ z₂ ∉ M)).card
      let qY := demandY y
      let ov0 := if ∃ M ∈ M₀, y ∈ M then 1 else 0
      let ov1 := r1 + pZ + exA + dY + qY - 6
      r F L a + (pZ + exA) + o F L y ≤ 7 + (ov0 + ov1) ∧
      d F L y + qY ≤ 4 + r F L a + ex F L a + (ov0 + ov1)) :
    EFL13Completion.Colorable F := by
  obtain ⟨D,sub,k,la,ry,proper,mixed,da,dc⟩ :=
    simultaneous cY allowed reserved row block demandY balance points cuts old rowcap colcap lists
  apply colorable_of_Z_M0_PrExtra g hL h5 hmax hfq hz₁ hz₂ hzne cY hHY_proper M₀
    hM₀_sub hM₀_out hM₀_disj hM₀_cap D k (sub.trans legal) proper mixed da dc
  intro e he
  have h := hLR e (mem_sdiff.mp he).1
  simp only [BKW.degL,BKW.degR] at la ry
  simpa only [la,ry] using h

theorem colorable_of_anchor_cuts {I J : Type*} [Fintype I] [Fintype J] {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h5 : L.card = 5)
    (hmax : ∀ M ∈ F, M.card ≤ 5)
    (hfq : (countL F 5 = 1 ∧ countL F 4 ≤ 4) ∨ (countL F 5 = 2 ∧ countL F 4 = 0))
    {z₁ z₂ : P} (hz₁ : z₁ ∉ L) (hz₂ : z₂ ∉ L) (hzne : z₁ ≠ z₂)
    (cY : Line → Fin 6)
    (hHY_proper : ∀ M ∈ (Hp F L).filter (fun M => M ≠ L ∧ z₁ ∉ M ∧ z₂ ∉ M),
      ∀ N ∈ (Hp F L).filter (fun M => M ≠ L ∧ z₁ ∉ M ∧ z₂ ∉ M),
      M ≠ N → ¬ Disjoint M N → cY M ≠ cY N)
    (M₀ : Finset Line)
    (hM₀_sub : M₀ ⊆ (Hp F L).filter (fun M => M ≠ L ∧ (z₁ ∈ M ∨ z₂ ∈ M)))
    (hM₀_out : ∀ M ∈ M₀, M ∈ Out F L)
    (hM₀_disj : ∀ M ∈ M₀, ∀ N ∈ M₀, M ≠ N → Disjoint M N)
    (hM₀_cap : ∀ L₁₂ ∈ F, z₁ ∈ L₁₂ → z₂ ∈ L₁₂ →
      let C := if L₁₂ ∈ M₀ then 6 else 5
      ((thru (Hp F L) z₁).erase L₁₂ \ M₀).card ≤ C ∧
      ((thru (Hp F L) z₂).erase L₁₂ \ M₀).card ≤ C)
    (allowed : Finset (P × P)) (reserved : P → Finset (Fin 6))
    (row : I → P) (block : J → P) (demandY : P → Nat)
    (legal : allowed ⊆ (E F L).filter (fun e => e.2 ≠ z₁ ∧ e.2 ≠ z₂))
    (balance : Fintype.card I + Fintype.card J = allowed.card)
    (points : ∀ y, demandY y + EFLSupplyHall.multiplicity block y = BKW.degR allowed y)
    (anchored : ∀ i, row i ∈ L)
    (small : ∀ a ∈ L.powerset, ((univ : Finset I).filter (row · ∈ a)).card ≤
      ∑ y : P, min (demandY y) (allowed.filter (fun e => e.1 ∈ a ∧ e.2 = y)).card)
    (old : ∀ a ∈ az F L z₁ z₂, base F L z₁ z₂ a cY ⊆ reserved a)
    (rowcap : ∀ a ∈ az F L z₁ z₂, (reserved a).card ≤ 3)
    (colcap : ∀ c, ((az F L z₁ z₂).filter (c ∈ reserved ·)).card ≤ 3)
    (lists : ∀ e ∈ allowed, max (EFLSupplyHall.multiplicity row e.1) (demandY e.2) ≤
      (available (hy F L z₁ z₂) cY reserved e).card)
    (hLR : ∀ e ∈ (E F L).filter (fun e => e.2 ≠ z₁ ∧ e.2 ≠ z₂),
      let a := e.1
      let y := e.2
      let r1 := ((thru (Anc F L) a).filter (fun M => z₁ ∉ M ∧ z₂ ∉ M)).card
      let pZ := ((E F L).filter (fun f => f.1 = a ∧ (f.2 = z₁ ∨ f.2 = z₂))).card
      let exA := EFLSupplyHall.multiplicity row a
      let dY := ((thru (Hp F L) y).filter (fun M => M ≠ L ∧ z₁ ∉ M ∧ z₂ ∉ M)).card
      let qY := demandY y
      let ov0 := if ∃ M ∈ M₀, y ∈ M then 1 else 0
      let ov1 := r1 + pZ + exA + dY + qY - 6
      r F L a + (pZ + exA) + o F L y ≤ 7 + (ov0 + ov1) ∧
      d F L y + qY ≤ 4 + r F L a + ex F L a + (ov0 + ov1)) :
    EFL13Completion.Colorable F := by
  apply colorable_of_cuts g hL h5 hmax hfq hz₁ hz₂ hzne cY hHY_proper M₀ hM₀_sub
    hM₀_out hM₀_disj hM₀_cap allowed reserved row block demandY legal balance points _ old rowcap colcap lists hLR
  apply EFLSupplyHall.cuts_of_min allowed row block demandY points
  intro a
  have r : univ.filter (row · ∈ a ∩ L) = univ.filter (row · ∈ a) := by
    ext i; simp [anchored]
  have restrict (y : P) : allowed.filter (fun e => e.1 ∈ a ∩ L ∧ e.2 = y) =
      allowed.filter (fun e => e.1 ∈ a ∧ e.2 = y) := by
    ext e
    by_cases h : e ∈ allowed
    · have hL' := (mem_E.mp (mem_filter.mp (legal h)).1).1
      simp [h,hL']
    · simp [h]
  simpa only [r,restrict] using small (a ∩ L) (mem_powerset.mpr inter_subset_right)

end EFLSupplyReserve
namespace EFLSupplyReserve
open Finset LL EFL13Rank5
variable {F : Finset Line} {L : Line} {u v : P}

private theorem pack_six (h5 : L.card = 5) (hu : u ∉ L) (hv : v ∉ L) (uv : u ≠ v)
    (T : Finset Line) (part : T ⊆ hy F L u v)
    (dis : (T : Set Line).PairwiseDisjoint (fun M => M \ L)) : T.card ≤ 3 := by
  classical
  have two (M) (hm : M ∈ T) : 2 ≤ (M \ L).card := by
    obtain ⟨hp,ne,_,_⟩ := mem_filter.mp (part hm)
    exact (mem_filter.mp hp).2.resolve_left ne
  let Y : Line := univ \ insert u (insert v L)
  have sizeY : Y.card = 6 := by
    simp [Y,card_sdiff_of_subset (subset_univ _),card_insert_of_notMem,hu,hv,uv,h5]
  have sub : T.biUnion (fun M => M \ L) ⊆ Y := by
    intro x hx
    obtain ⟨M,hm,hx⟩ := mem_biUnion.mp hx
    obtain ⟨_,_,nu,nv⟩ := mem_filter.mp (part hm)
    obtain ⟨xm,nl⟩ := mem_sdiff.mp hx
    have xu : x ≠ u := fun h => nu (h ▸ xm)
    have xv : x ≠ v := fun h => nv (h ▸ xm)
    simp [Y,xu,xv,nl]
  have le := card_le_card sub
  rw [card_biUnion dis,sizeY] at le
  have low : (∑ _M ∈ T, (2 : Nat)) ≤ ∑ M ∈ T, (M \ L).card := sum_le_sum two
  simp only [sum_const,nsmul_eq_mul] at low
  have bound : T.card * 2 ≤ 6 := low.trans le
  omega

/-- On the original 13 points, the base colouring already respects both three-anchor
bounds. A projected line uses at least two of the six exterior points. -/
theorem base_caps (g : Space F) (hL : L ∈ F) (h5 : L.card = 5)
    (hu : u ∉ L) (hv : v ∉ L) (uv : u ≠ v) (cy : Line → Fin 6)
    (proper : ∀ M ∈ hy F L u v, ∀ N ∈ hy F L u v, M ≠ N → ¬ Disjoint M N → cy M ≠ cy N) :
    (∀ a ∈ az F L u v, (base F L u v a cy).card ≤ 3) ∧
    (∀ c, ((az F L u v).filter (fun a => c ∈ base F L u v a cy)).card ≤ 3) := by
  classical
  have lift {M a} (hm : M ∈ (thru (Anc F L) a).filter (fun M => u ∉ M ∧ v ∉ M)) : M ∈ hy F L u v := by
    obtain ⟨hm,off⟩ := mem_filter.mp hm
    have h := (mem_thru.mp hm).1
    exact mem_filter.mpr ⟨anc_subset_hp h,(mem_filter.mp h).2.1,off⟩
  constructor
  · intro a ha
    apply card_image_le.trans
    apply pack_six h5 hu hv uv _ (fun _ hm => lift hm)
    intro M hm N hn ne
    rw [Function.onFun,disjoint_left]
    intro x xm xn
    have hitM := mem_thru.mp (mem_filter.mp hm).1
    have hitN := mem_thru.mp (mem_filter.mp hn).1
    have ax : a ≠ x := fun e => (mem_sdiff.mp xm).2 (e ▸ (mem_filter.mp ha).1)
    exact ne (g.eq (mem_filter.mp hitM.1).1 (mem_filter.mp hitN.1).1 ax hitM.2
      (mem_sdiff.mp xm).1 hitN.2 (mem_sdiff.mp xn).1)
  · intro c
    let T := (hy F L u v).filter (fun M => cy M = c)
    have small : T.card ≤ 3 := by
      apply pack_six h5 hu hv uv _ (filter_subset _ _)
      intro M hm N hn ne
      obtain ⟨m,mc⟩ := mem_filter.mp hm
      obtain ⟨n,nc⟩ := mem_filter.mp hn
      have dis : Disjoint M N := by
        by_contra clash
        exact proper M m N n ne clash (mc.trans nc.symm)
      exact dis.mono sdiff_subset sdiff_subset
    have sub : (az F L u v).filter (fun a => c ∈ base F L u v a cy) ⊆ T.biUnion (fun M => M ∩ L) := by
      intro a ha
      obtain ⟨hz,hc⟩ := mem_filter.mp ha
      obtain ⟨M,hm,col⟩ := mem_image.mp hc
      exact mem_biUnion.mpr ⟨M,mem_filter.mpr ⟨lift hm,col⟩,
        mem_inter.mpr ⟨(mem_thru.mp (mem_filter.mp hm).1).2,(mem_filter.mp hz).1⟩⟩
    have one (M) (hm : M ∈ T) : (M ∩ L).card ≤ 1 := by
      obtain ⟨hp,ne,_,_⟩ := mem_filter.mp (mem_filter.mp hm).1
      exact g.linear M (mem_filter.mp hp).1 L hL ne
    calc
      _ ≤ _ := card_le_card sub
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _M ∈ T, 1 := sum_le_sum one
      _ ≤ 3 := by simpa using small
end EFLSupplyReserve

namespace EFLSupplyStar
open Finset LL EFL13Rank5

def edges (a x y z : P) : Finset (P × P) := {(a,x),(a,y),(a,z)}
def hits (H : Finset Line) (a x : P) := H.filter (fun M => a ∈ M ∨ x ∈ M)
def pool (H : Finset Line) (cy : Line → Fin 6) (a x : P) : Finset (Fin 6) :=
  univ \ (hits H a x).image cy

theorem lower (H : Finset Line) (cy : Line → Fin 6) (a x : P) :
    6 - (hits H a x).card ≤ (pool H cy a x).card := by
  rw [pool,card_sdiff_of_subset (subset_univ _)]
  simpa using Nat.sub_le_sub_left (card_image_le (s := hits H a x) (f := cy)) 6

/-- A row of three extras may use point lists of sizes 1, 2, 3 respectively. -/
theorem ordered_three (H : Finset Line) (cy : Line → Fin 6) (a x y z : P)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : (hits H a x).card ≤ 5) (hy : (hits H a y).card ≤ 4) (hz : (hits H a z).card ≤ 3) :
    ∃ k : P × P → Fin 6,
      (∀ e ∈ edges a x y z, ∀ f ∈ edges a x y z, e ≠ f →
        (e.1 = f.1 ∨ e.2 = f.2) → k e ≠ k f) ∧
      (∀ e ∈ edges a x y z, ∀ M ∈ H, (e.1 ∈ M ∨ e.2 ∈ M) → cy M ≠ k e) := by
  have p := lower H cy a x
  have q := lower H cy a y
  have r := lower H cy a z
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (pool H cy a x).card by omega)
  obtain ⟨j,hj,hji⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i} : Finset (Fin 6)).card < (pool H cy a y).card by rw [card_singleton]; omega)
  have size : ({i,j} : Finset (Fin 6)).card ≤ 2 := card_le_two
  obtain ⟨l,hl,hlij⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset (Fin 6)).card < (pool H cy a z).card by omega)
  simp only [mem_singleton] at hji
  simp only [mem_insert,mem_singleton,not_or] at hlij
  let k (e : P × P) := if e.2=x then i else if e.2=y then j else l
  have inv (v : P) (c : Fin 6) (hc : c ∈ pool H cy a v) (M) (hm : M ∈ H)
      (hit : a ∈ M ∨ v ∈ M) : cy M ≠ c :=
    fun eq => (mem_sdiff.mp hc).2 (mem_image.mpr ⟨M,mem_filter.mpr ⟨hm,hit⟩,eq⟩)
  refine ⟨k,?_,?_⟩
  · intro e he f hf ne _
    simp only [edges,mem_insert,mem_singleton] at he hf
    rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl <;>
      simp_all [k,Ne.symm]
  · intro e he M hm hit
    simp only [edges,mem_insert,mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · simpa [k] using inv x i hi M hm hit
    · simpa [k,xy.symm] using inv y j hj M hm hit
    · simpa [k,xz.symm,yz.symm] using inv z l hl M hm hit

end EFLSupplyStar
namespace EFLSupplyReserve
open Finset LL EFL13Rank5
variable {F : Finset Line} {L : Line} {u v : P}

/-- If colour c is free at an exterior point y, its old lines fit on the other five
points. At most two AZ anchors can then have used c already. -/
theorem free_column (g : Space F) (hL : L ∈ F) (h5 : L.card = 5)
    (hu : u ∉ L) (hv : v ∉ L) (uv : u ≠ v) (cy : Line → Fin 6)
    (proper : ∀ M ∈ hy F L u v, ∀ N ∈ hy F L u v, M ≠ N → ¬ Disjoint M N → cy M ≠ cy N)
    (y : P) (yl : y ∉ L) (yu : y ≠ u) (yv : y ≠ v) (c : Fin 6)
    (free : ∀ M ∈ hy F L u v, y ∈ M → cy M ≠ c) :
    ((az F L u v).filter (fun a => c ∈ base F L u v a cy)).card ≤ 2 := by
  classical
  let T := (hy F L u v).filter (fun M => cy M = c)
  let Y : Line := univ \ insert y (insert u (insert v L))
  have cardY : Y.card = 5 := by
    simp [Y,card_sdiff_of_subset (subset_univ _),card_insert_of_notMem,hu,hv,uv,h5,yl,yu,yv]
  have sub : T.biUnion (fun M => M \ L) ⊆ Y := by
    intro x hx
    obtain ⟨M,hm,xm⟩ := mem_biUnion.mp hx
    obtain ⟨hyM,mc⟩ := mem_filter.mp hm
    obtain ⟨_,_,nu,nv⟩ := mem_filter.mp hyM
    obtain ⟨hit,nl⟩ := mem_sdiff.mp xm
    have xu : x ≠ u := fun h => nu (h ▸ hit)
    have xv : x ≠ v := fun h => nv (h ▸ hit)
    have xy : x ≠ y := fun h => free M hyM (h ▸ hit) mc
    simp [Y,xu,xv,xy,nl]
  have dis : (T : Set Line).PairwiseDisjoint (fun M => M \ L) := by
    intro M hm N hn ne
    obtain ⟨m,mc⟩ := mem_filter.mp hm
    obtain ⟨n,nc⟩ := mem_filter.mp hn
    have hd : Disjoint M N := by
      by_contra clash
      exact proper M m N n ne clash (mc.trans nc.symm)
    exact hd.mono sdiff_subset sdiff_subset
  have two : (∑ _M ∈ T, (2:Nat)) ≤ ∑ M ∈ T, (M \ L).card := by
    apply sum_le_sum
    intro M hm
    obtain ⟨hp,ne,_,_⟩ := mem_filter.mp (mem_filter.mp hm).1
    exact (mem_filter.mp hp).2.resolve_left ne
  have sum := card_le_card sub
  rw [card_biUnion dis,cardY] at sum
  simp only [sum_const,nsmul_eq_mul] at two
  have twice : T.card * 2 ≤ 5 := two.trans sum
  have anchors : (az F L u v).filter (fun a => c ∈ base F L u v a cy) ⊆ T.biUnion (fun M => M ∩ L) := by
    intro a ha
    obtain ⟨haz,hc⟩ := mem_filter.mp ha
    obtain ⟨M,hm,col⟩ := mem_image.mp hc
    obtain ⟨ht,off⟩ := mem_filter.mp hm
    obtain ⟨hanc,hit⟩ := mem_thru.mp ht
    have hhy : M ∈ hy F L u v := mem_filter.mpr ⟨anc_subset_hp hanc,(mem_filter.mp hanc).2.1,off⟩
    exact mem_biUnion.mpr ⟨M,mem_filter.mpr ⟨hhy,col⟩,mem_inter.mpr ⟨hit,(mem_filter.mp haz).1⟩⟩
  calc
    _ ≤ _ := card_le_card anchors
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _M ∈ T, 1 := sum_le_sum (fun M hm => by
      obtain ⟨hp,ne,_,_⟩ := mem_filter.mp (mem_filter.mp hm).1
      exact g.linear M (mem_filter.mp hp).1 L hL ne)
    _ = T.card := by simp
    _ ≤ 2 := by omega

def star (a : P) (S : Finset P) : Finset (P × P) := S.image (fun y => (a,y))

/-- Select the colours for a single anchor, including when that anchor belongs to AZ. -/
theorem star_supply (g : Space F) (hL : L ∈ F) (h5 : L.card = 5)
    (hu : u ∉ L) (hv : v ∉ L) (uv : u ≠ v) (cy : Line → Fin 6)
    (proper : ∀ M ∈ hy F L u v, ∀ N ∈ hy F L u v, M ≠ N → ¬ Disjoint M N → cy M ≠ cy N)
    (a : P) (S : Finset P)
    (leg : star a S ⊆ (E F L).filter (fun e => e.2 ≠ u ∧ e.2 ≠ v))
    (cap : a ∈ az F L u v → (base F L u v a cy).card + S.card ≤ 3)
    (hall : ∀ t : Finset S, t.card ≤ (t.biUnion (fun y => EFLSupplyStar.pool (hy F L u v) cy a y.val)).card) :
    ∃ k : P × P → Fin 6,
      (∀ e ∈ star a S, ∀ f ∈ star a S, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → k e ≠ k f) ∧
      (∀ e ∈ star a S, ∀ M ∈ hy F L u v, (e.1 ∈ M ∨ e.2 ∈ M) → cy M ≠ k e) ∧
      (∀ b ∈ az F L u v, (base F L u v b cy ∪ extraAt (star a S) b k).card ≤ 3) ∧
      (∀ c : Fin 6, ((az F L u v).filter (fun b => c ∈ base F L u v b cy ∪ extraAt (star a S) b k)).card ≤ 3) := by
  classical
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp hall
  let k (e : P × P) : Fin 6 := if h : e.2 ∈ S then f ⟨e.2,h⟩ else 0
  have kval y (hy : y ∈ S) : k (a,y) = f ⟨y,hy⟩ := by simp [k,hy]
  have mixed : ∀ e ∈ star a S, ∀ M ∈ hy F L u v, (e.1 ∈ M ∨ e.2 ∈ M) → cy M ≠ k e := by
    intro e he M hm hit
    obtain ⟨y,ys,rfl⟩ := mem_image.mp he
    rw [kval y ys]
    exact fun eq => (mem_sdiff.mp (mem ⟨y,ys⟩)).2 (mem_image.mpr ⟨M,mem_filter.mpr ⟨hm,hit⟩,eq⟩)
  have old := base_caps g hL h5 hu hv uv cy proper
  have at_a {b : P} {c : Fin 6} (h : c ∈ extraAt (star a S) b k) :
      a = b ∧ ∃ y ∈ S, k (a,y) = c := by
    obtain ⟨e,he,eq⟩ := mem_image.mp h
    obtain ⟨hs,row⟩ := mem_filter.mp he
    obtain ⟨y,ys,rfl⟩ := mem_image.mp hs
    exact ⟨row,y,ys,eq⟩
  refine ⟨k,?_,mixed,?_,?_⟩
  · intro e he e' hf different _ same
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hf
    rw [kval x hx,kval y hy] at same
    exact different (congrArg (fun t : P => (a,t)) (congrArg Subtype.val (inj same)))
  · intro b hb
    by_cases h : a = b
    · subst b
      have count : (extraAt (star a S) a k).card ≤ S.card :=
        card_image_le.trans ((card_filter_le _ _).trans card_image_le)
      exact (card_union_le _ _).trans ((Nat.add_le_add_left count _).trans (cap hb))
    · have empty : extraAt (star a S) b k = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun _ hc => h (at_a hc).1)
      simpa [empty] using old.1 b hb
  · intro c
    let B := (az F L u v).filter (fun b => c ∈ base F L u v b cy)
    let T := (az F L u v).filter (fun b => c ∈ base F L u v b cy ∪ extraAt (star a S) b k)
    by_cases existsExtra : ∃ y ∈ S, k (a,y) = c
    · obtain ⟨y,ys,eq⟩ := existsExtra
      have hy : (a,y) ∈ star a S := mem_image_of_mem _ ys
      obtain ⟨ey,nu,nv⟩ := mem_filter.mp (leg hy)
      have bound := free_column g hL h5 hu hv uv cy proper y (mem_E.mp ey).2.1 nu nv c
        (fun M hm hit => eq ▸ mixed (a,y) hy M hm (Or.inr hit))
      have sub : T ⊆ insert a B := by
        intro b hb
        obtain ⟨hz,hc⟩ := mem_filter.mp hb
        rcases mem_union.mp hc with p | q
        · exact mem_insert_of_mem (mem_filter.mpr ⟨hz,p⟩)
        · exact mem_insert.mpr (Or.inl (at_a q).1.symm)
      have le := (card_le_card sub).trans (card_insert_le a B)
      change B.card ≤ 2 at bound
      change T.card ≤ 3
      omega
    · apply (card_le_card ?_).trans (old.2 c)
      intro b hb
      obtain ⟨hz,hc⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨hz, (mem_union.mp hc).resolve_right (fun h => existsExtra (at_a h).2)⟩
end EFLSupplyReserve
namespace EFLSupplyReserve
open Finset LL
theorem room (H : Finset Line) (cy : Line → Fin 6)
    (proper : ∀ M ∈ H, ∀ N ∈ H, M ≠ N → ¬ Disjoint M N → cy M ≠ cy N)
    (reserved : P → Finset (Fin 6)) (e : P × P) :
    (available H cy reserved e).card + (H.filter (e.2 ∈ ·)).card ≤ 6 := by
  let T := H.filter (e.2 ∈ ·)
  have inject : Set.InjOn cy (T : Set Line) := by
    intro M hm N hn eq
    by_contra ne
    obtain ⟨m,hitm⟩ := mem_filter.mp hm
    obtain ⟨n,hitn⟩ := mem_filter.mp hn
    exact proper M m N n ne (fun dis => disjoint_left.mp dis hitm hitn) eq
  have inside : available H cy reserved e ⊆ (T.image cy)ᶜ := by
    intro c hc
    apply mem_compl.mpr
    intro used
    obtain ⟨M,hm,hc'⟩ := mem_image.mp used
    obtain ⟨hM,hit⟩ := mem_filter.mp hm
    exact (mem_sdiff.mp hc).2 (mem_image.mpr ⟨M,mem_filter.mpr ⟨hM,Or.inr hit⟩,hc'⟩)
  have sum := card_compl_add_card (T.image cy)
  rw [card_image_of_injOn inject] at sum
  exact (Nat.add_le_add_right (card_le_card inside) T.card).trans_eq (by simpa using sum)
end EFLSupplyReserve

namespace EFLSupplyReserve
open Finset LL EFL13Rank5
theorem colorable_of_star_cuts {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h5 : L.card = 5)
    (hmax : ∀ M ∈ F, M.card ≤ 5)
    (hfq : (countL F 5 = 1 ∧ countL F 4 ≤ 4) ∨ (countL F 5 = 2 ∧ countL F 4 = 0))
    {z₁ z₂ : P} (hz₁ : z₁ ∉ L) (hz₂ : z₂ ∉ L) (hzne : z₁ ≠ z₂)
    (cY : Line → Fin 6)
    (hHY_proper : ∀ M ∈ (Hp F L).filter (fun M => M ≠ L ∧ z₁ ∉ M ∧ z₂ ∉ M),
      ∀ N ∈ (Hp F L).filter (fun M => M ≠ L ∧ z₁ ∉ M ∧ z₂ ∉ M),
      M ≠ N → ¬ Disjoint M N → cY M ≠ cY N)
    (M₀ : Finset Line)
    (hM₀_sub : M₀ ⊆ (Hp F L).filter (fun M => M ≠ L ∧ (z₁ ∈ M ∨ z₂ ∈ M)))
    (hM₀_out : ∀ M ∈ M₀, M ∈ Out F L)
    (hM₀_disj : ∀ M ∈ M₀, ∀ N ∈ M₀, M ≠ N → Disjoint M N)
    (hM₀_cap : ∀ L₁₂ ∈ F, z₁ ∈ L₁₂ → z₂ ∈ L₁₂ →
      let C := if L₁₂ ∈ M₀ then 6 else 5
      ((thru (Hp F L) z₁).erase L₁₂ \ M₀).card ≤ C ∧
      ((thru (Hp F L) z₂).erase L₁₂ \ M₀).card ≤ C)
    (anchor : P) (possible required : Finset P) (need : Nat)
    (legal : star anchor possible ⊆ (E F L).filter (fun e => e.2 ≠ z₁ ∧ e.2 ≠ z₂))
    (sub : required ⊆ possible) (lower : required.card ≤ need) (upper : need ≤ possible.card)
    (cap : anchor ∈ az F L z₁ z₂ → (base F L z₁ z₂ anchor cY).card + need ≤ 3)
    (cuts : ∀ t ⊆ possible, t.card ≤
      (t.biUnion (EFLSupplyStar.pool (hy F L z₁ z₂) cY anchor)).card +
      (if t ⊆ required then 0 else possible.card - need))
    (hLR : ∀ e ∈ (E F L).filter (fun e => e.2 ≠ z₁ ∧ e.2 ≠ z₂),
      ∀ n : Nat, (if e.2 ∈ required then 1 else 0) ≤ n →
      n ≤ (if e.2 ∈ possible then 1 else 0) →
      let a := e.1
      let y := e.2
      let r1 := ((thru (Anc F L) a).filter (fun M => z₁ ∉ M ∧ z₂ ∉ M)).card
      let pZ := ((E F L).filter (fun f => f.1 = a ∧ (f.2 = z₁ ∨ f.2 = z₂))).card
      let exA := if a = anchor then need else 0
      let dY := ((thru (Hp F L) y).filter (fun M => M ≠ L ∧ z₁ ∉ M ∧ z₂ ∉ M)).card
      let qY := n
      let ov0 := if ∃ M ∈ M₀, y ∈ M then 1 else 0
      let ov1 := r1 + pZ + exA + dY + qY - 6
      r F L a + (pZ + exA) + o F L y ≤ 7 + (ov0 + ov1) ∧
      d F L y + qY ≤ 4 + r F L a + ex F L a + (ov0 + ov1)) :
    EFL13Completion.Colorable F := by
  obtain ⟨S,requiredIn,within,sz,hall⟩ :=
    EFLSupplyHall.partial_hall possible required need _ sub lower upper cuts
  have law : star anchor S ⊆ (E F L).filter (fun e => e.2 ≠ z₁ ∧ e.2 ≠ z₂) :=
    (image_subset_image within).trans legal
  obtain ⟨k,proper,mixed,da,dc⟩ := star_supply g hL h5 hz₁ hz₂ hzne cY hHY_proper anchor S law
    (by simpa only [sz] using cap) hall
  apply colorable_of_Z_M0_PrExtra g hL h5 hmax hfq hz₁ hz₂ hzne cY hHY_proper M₀ hM₀_sub
    hM₀_out hM₀_disj hM₀_cap (star anchor S) k law proper mixed da dc
  intro e he
  have inj : Function.Injective (fun y : P => (anchor,y)) := fun _ _ h => congrArg Prod.snd h
  have row : ((star anchor S).filter (fun f => f.1 = e.1)).card =
      (if e.1 = anchor then need else 0) := by
    by_cases h : e.1 = anchor <;> simp [star,filter_image,card_image_of_injective _ inj,h,eq_comm,sz]
  have point : ((star anchor S).filter (fun f => f.2 = e.2)).card =
      (if e.2 ∈ S then 1 else 0) := by
    rw [star,filter_image,card_image_of_injective _ inj]
    by_cases h : e.2 ∈ S
    · have eq : S.filter (fun y => y = e.2) = {e.2} := by ext y; by_cases q : y = e.2 <;> simp [q,h]
      simpa only [ite_eq_left h,card_singleton] using congrArg Finset.card eq
    · simp [h]
  have lo : (if e.2 ∈ required then 1 else 0 : Nat) ≤ (if e.2 ∈ S then 1 else 0) := by
    by_cases h : e.2 ∈ required
    · simp [h,requiredIn h]
    · simp [h]
  have hi : (if e.2 ∈ S then 1 else 0 : Nat) ≤ (if e.2 ∈ possible then 1 else 0) := by
    by_cases h : e.2 ∈ S
    · simp [h,within h]
    · simp [h]
  simpa only [row,point] using hLR e (mem_sdiff.mp he).1 _ lo hi

theorem monotone_arithmetic (r1 r2 pZ exA dY dZ qY ov α o ex : Nat)
    (geometry : dY + dZ = α + o)
    (left : dZ + 2 ≤ 2*r1 + (r2+pZ) + exA + ex + ov)
    (right : r2+dZ ≤ 1+α+ov+qY) :
    let overlap := r1 + pZ + exA + dY + qY - 6
    (r1+r2) + (pZ+exA) + o ≤ 7 + (ov+overlap) ∧
    (dY+dZ) + qY ≤ 4 + (r1+r2) + ex + (ov+overlap) := by
  dsimp; omega

end EFLSupplyReserve
