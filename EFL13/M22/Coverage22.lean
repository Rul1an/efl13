module
public import EFL13.M22.PackingCases
public import EFL13.M20.Telling
@[expose] public section

namespace EFLM22Eleven
open Finset EFL13Geometry EFL13Completion EFL13RankSixCatalogue
set_option maxRecDepth 8192

private def short (Q : Family) : Family := Q.filter (fun L => L.card ≤ 3)

private def asTile : Line ↪ Tile := ⟨encode,encode_injective⟩

private theorem asTile_mask (L : Line) : line (asTile L).mask = L := encode_line L

private theorem short_cover {Q : Family} (h : EFLLeeg15.Lineair Q)
    (pair5 : count Q 2 = 5) {K : List Nat}
    (skel : Q.filter (fun L => 4 ≤ L.card) = EFLLeeg15.sk K) :
    Exact ((short Q).map asTile) (initial K) 5 := by
  let S := short Q
  have pq : ∀ L ∈ S, L ∈ Q := fun L hL => (mem_filter.mp hL).1
  have extm {m : Nat} (hm : m ∈ K) : line m ∈ Q.filter (fun L => 4 ≤ L.card) := by
    rw [skel]
    exact EFLLeeg15.mem_sk.mpr ⟨m,hm,rfl⟩
  have noShortBlocked (e : Nat) (L : Line) (hL : L ∈ S) (hx : HasCell L e) :
      ¬ ∃ m ∈ K, HasCell (line m) e := by
    rintro ⟨m,hm,u,hu,v,hv,uv,eq⟩
    obtain ⟨x,hx,y,hy,xy,ex⟩ := hx
    obtain ⟨rfl,rfl⟩ := cell_eq (eq.trans ex.symm)
    have hM := mem_filter.mp (extm hm)
    have eqL := EFLLeeg15.uniekL h (pq L hL) hM.1 (ne_of_lt xy) hx hy hu hv
    have low := (mem_filter.mp hL).2
    rw [eqL] at low
    omega
  refine ⟨?_,?_,?_,?_⟩
  · have eq : ((S.map asTile).filter (fun t => t.pair = true)) =
        (S.filter (fun L => L.card = 2)).map asTile := by
      rw [filter_map]
      congr 1
      exact filter_congr (fun L _ => encode_pair L)
    have hS : S.filter (fun L => L.card = 2) = Q.filter (fun L => L.card = 2) := by
      ext L
      simp only [S,short,mem_filter]
      constructor
      · rintro ⟨⟨hQ,_⟩,eq⟩
        exact ⟨hQ,eq⟩
      · rintro ⟨hQ,eq⟩
        exact ⟨⟨hQ,by omega⟩,eq⟩
    rw [eq,card_map,hS]
    exact pair5
  · intro t ht
    obtain ⟨L,hL,rfl⟩ := mem_map.mp ht
    have atLeast := h.size L (pq L hL)
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (by omega : 1 < L.card)
    have ex : ∃ e, HasCell L e := by
      rcases lt_or_gt_of_ne ne with xy | xy
      · exact ⟨cell x y,x,hx,y,hy,xy,rfl⟩
      · exact ⟨cell y x,y,hy,x,hx,xy,rfl⟩
    obtain ⟨e,he⟩ := ex
    have b := (encode_edges L e).mpr he
    change (asTile L).edges.testBit e = true at b
    intro hz
    simp [hz] at b
  · intro t ht u hu ne e hte hue
    obtain ⟨L,hL,rfl⟩ := mem_map.mp ht
    obtain ⟨M,hM,rfl⟩ := mem_map.mp hu
    obtain ⟨x,hx,y,hy,xy,ex⟩ := (encode_edges L e).mp hte
    obtain ⟨i,hi,j,hj,ij,ey⟩ := (encode_edges M e).mp hue
    obtain ⟨rfl,rfl⟩ := cell_eq (ey.trans ex.symm)
    exact ne (congrArg asTile (EFLLeeg15.uniekL h (pq L hL) (pq M hM) (ne_of_lt xy) hx hy hi hj))
  · intro e
    rw [initial_spec]
    constructor
    · rintro ⟨⟨x,_,y,_,xy,ex⟩,no⟩
      obtain ⟨L,hL,hx,hy⟩ := h.cover x y (ne_of_lt xy)
      have small : L.card ≤ 3 := by
        by_contra large
        have hK : L ∈ EFLLeeg15.sk K := by
          rw [← skel]
          exact mem_filter.mpr ⟨hL,by omega⟩
        obtain ⟨m,hm,rfl⟩ := EFLLeeg15.mem_sk.mp hK
        exact no ⟨m,hm,x,hx,y,hy,xy,ex⟩
      exact ⟨asTile L,mem_map_of_mem _ (mem_filter.mpr ⟨hL,small⟩),
        (encode_edges L e).mpr ⟨x,hx,y,hy,xy,ex⟩⟩
    · rintro ⟨t,ht,he⟩
      obtain ⟨L,hL,rfl⟩ := mem_map.mp ht
      have hh := (encode_edges L e).mp he
      have block := noShortBlocked e L hL hh
      obtain ⟨x,_,y,_,xy,eq⟩ := hh
      exact ⟨⟨x,mem_univ _,y,mem_univ _,xy,eq⟩,block⟩

private theorem short_available {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card)
    {t : Tile} (ht : t ∈ (short Q).map asTile) : t ∈ pool := by
  obtain ⟨L,hL,rfl⟩ := mem_map.mp ht
  obtain ⟨hq,small⟩ := mem_filter.mp hL
  have := size L hq
  exact encode_mem_pool (by omega)

private theorem from_line_mask {r : List Row} {m : Nat} (h : m ∈ r.map Prod.fst) :
    line m ∈ family r := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩)

theorem witnesses_count : witnesses.length = 47 := by decide +kernel

private theorem witnesses_length : witnesses.all (fun r => r.length == 22) = true := by decide +kernel

/-- Each exact 22-line family with the specified normalized skeleton occurs
as an actual entry of the checked 47-record table. -/
theorem normalized_coverage {Q : Family} (h : EFLLeeg15.Lineair Q)
    (pair5 : count Q 2 = 5) (m22 : Q.card = 22) {K : List Nat} (hK : K ∈ EFLLeeg15.reps)
    (skel : Q.filter (fun L => 4 ≤ L.card) = EFLLeeg15.sk K) :
    ∃ r ∈ witnesses, Q = family r := by
  obtain ⟨tree,valid⟩ := packed_reps hK
  obtain ⟨w,hw,seen,rem⟩ :=
    check_sound valid (fun _ ht => short_available h.size ht) (short_cover h pair5 skel)
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
  have incl : Q ⊆ family r := by
    intro L hL
    by_cases large : 4 ≤ L.card
    · have hsk : L ∈ EFLLeeg15.sk K := by rw [← skel]; exact mem_filter.mpr ⟨hL,large⟩
      obtain ⟨m,hm,rfl⟩ := EFLLeeg15.mem_sk.mp hsk
      exact from_line_mask (seen m hm)
    · have shortL : L ∈ short Q := mem_filter.mpr ⟨hL,by omega⟩
      have mw := from_line_mask (rem (asTile L) (mem_map_of_mem _ shortL))
      rwa [asTile_mask] at mw
  have upper : (family r).card ≤ 22 := by
    have len : r.length = 22 := beq_iff_eq.mp (List.all_eq_true.mp witnesses_length r hr)
    simpa [family,len] using (List.toFinset_card_le (l := r.map (fun v => line v.1)))
  exact ⟨r,hr,eq_of_subset_of_card_le incl (by rwa [m22])⟩

private theorem exact_map {Q : Family} (h : EFLLeeg15.Lineair Q) (σ : Equiv.Perm P) :
    EFLLeeg15.Lineair (Q.map (EFLLeeg15.lineEmb σ)) where
  size := by
    intro L hL
    obtain ⟨M,hM,rfl⟩ := mem_map.mp hL
    simpa only [EFLLeeg15.card_lineEmb] using h.size M hM
  linear := by
    intro L hL M hM ne
    obtain ⟨L',hL',rfl⟩ := mem_map.mp hL
    obtain ⟨M',hM',rfl⟩ := mem_map.mp hM
    simp only [EFLLeeg15.lineEmb_apply,← map_inter,card_map]
    exact h.linear L' hL' M' hM' (fun e => ne (congrArg _ e))
  cover := by
    intro x y ne
    obtain ⟨L,hL,hx,hy⟩ := h.cover (σ.symm x) (σ.symm y) (fun e => ne (σ.symm.injective e))
    exact ⟨EFLLeeg15.lineEmb σ L,mem_map_of_mem _ hL,by simp [mem_map_equiv,hx],
      by simp [mem_map_equiv,hy]⟩

/-- Unconditional labelled coverage modulo point permutations, using actual NF15. -/
theorem m22_p5_t11_q5_f1_catalogue {Q : Family} (h : EFLLeeg15.Lineair Q)
    (p5 : count Q 2 = 5) (q5 : count Q 4 = 5) (f1 : count Q 5 = 1)
    (m22 : Q.card = 22) (cap : ∀ L ∈ Q, L.card ≤ 5) :
    ∃ (σ : Equiv.Perm P) (r : List Row), r ∈ witnesses ∧ Q = (family r).map (EFLLeeg15.lineEmb σ) := by
  let S := Q.filter (fun L => 4 ≤ L.card)
  have shape : EFLLeeg15.Skelet15 S := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro L hL
      obtain ⟨hQ,large⟩ := mem_filter.mp hL
      have := cap L hQ
      omega
    · intro L hL M hM ne
      exact h.linear L (mem_filter.mp hL).1 M (mem_filter.mp hM).1 ne
    · change (S.filter (fun L => L.card = 5)).card = 1
      have eq : S.filter (fun L => L.card = 5) = Q.filter (fun L => L.card = 5) := by
        ext L
        simp only [S,mem_filter]
        constructor
        · rintro ⟨⟨hQ,_⟩,eq⟩
          exact ⟨hQ,eq⟩
        · rintro ⟨hQ,eq⟩
          exact ⟨⟨hQ,by omega⟩,eq⟩
      rwa [eq]
    · change (S.filter (fun L => L.card = 4)).card = 5
      have eq : S.filter (fun L => L.card = 4) = Q.filter (fun L => L.card = 4) := by
        ext L
        simp only [S,mem_filter]
        constructor
        · rintro ⟨⟨hQ,_⟩,eq⟩
          exact ⟨hQ,eq⟩
        · rintro ⟨hQ,eq⟩
          exact ⟨⟨hQ,by omega⟩,eq⟩
      rwa [eq]
  obtain ⟨σ,K,hK,hs⟩ := EFLLeeg15.nf15 S shape
  let R := Q.map (EFLLeeg15.lineEmb σ.symm)
  have rsk : R.filter (fun L => 4 ≤ L.card) = EFLLeeg15.sk K := by
    rw [show R = Q.map (EFLLeeg15.lineEmb σ.symm) from rfl,
      EFLLeeg15.filter_map_lineEmb _ _ (fun n => 4 ≤ n)]
    change S.map (EFLLeeg15.lineEmb σ.symm) = _
    rw [hs,EFLLeeg15.map_lineEmb_symm]
  have rp : count R 2 = 5 := by
    change ((Q.map (EFLLeeg15.lineEmb σ.symm)).filter (fun L => L.card = 2)).card = _
    rw [EFLLeeg15.filter_map_lineEmb _ _ (fun n => n = 2),card_map]
    exact p5
  have rc : R.card = 22 := by rw [show R = Q.map (EFLLeeg15.lineEmb σ.symm) from rfl,card_map,m22]
  obtain ⟨r,hr,heq⟩ := normalized_coverage (exact_map h σ.symm) rp rc hK rsk
  refine ⟨σ,r,hr,?_⟩
  rw [← heq]
  exact (EFLLeeg15.map_lineEmb_symm σ.symm Q).symm

/-- The m=22 profile p=5, t=11, q=5, f=1 is 13-colourable. -/
theorem m22_p5_t11_q5_f1_colorable {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : Linear Q) (cover : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (p5 : count Q 2 = 5) (q5 : count Q 4 = 5) (f1 : count Q 5 = 1) (m22 : Q.card = 22) :
    Colorable Q := by
  obtain ⟨σ,r,hr,rfl⟩ := m22_p5_t11_q5_f1_catalogue ⟨size,lin,cover⟩ p5 q5 f1 m22 cap
  have eq : (family r).map (EFLLeeg15.lineEmb σ) = permFamily σ (family r) := by
    ext L
    simp [permFamily,mem_map]
  rw [eq]
  exact colorable_permFamily σ (witnesses_sound hr).1

end EFLM22Eleven
