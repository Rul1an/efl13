module
public import EFL13.BuitenGewicht24
@[expose] public section

namespace EFL13Geometry
open Finset
variable {Q : Family} {F T U : Line}

private def V (F T U : Line) : Line := univ \ (F ∪ (T ∪ U))
private def D (Q : Family) : Family := m24_atRank Q 4
private def hitD (Q : Family) : Line := (D Q).biUnion id
private def Good (Q : Family) (T U : Line) : Line := (T ∪ U) \ hitD Q
private def Clear (Q : Family) (F : Line) : Line := F \ hitD Q
private def E (Q : Family) (F : Line) := m24_exterior Q F
private def A (Q : Family) (F : Line) := m24_anchored Q F
private def p (Q : Family) (F : Line) (x : Fin 13) := (m24_rowRank (A Q F) x 2).card
private def t (Q : Family) (F : Line) (x : Fin 13) := (m24_rowRank (A Q F) x 3).card
private def q (Q : Family) (F : Line) (x : Fin 13) := (m24_rowRank (A Q F) x 4).card
private def b (Q : Family) (F : Line) (x : Fin 13) := (m24_star (E Q F) x).card

private theorem outer_mem (hE : E Q F = {T,U}) : T ∈ E Q F ∧ U ∈ E Q F := by
  rw [hE]
  simp

private theorem disjoint_W (hE : E Q F = {T,U}) : Disjoint F (T ∪ U) := by
  obtain ⟨hT,hU⟩ := outer_mem hE
  exact disjoint_union_right.mpr ⟨(mem_filter.mp hT).2.symm,(mem_filter.mp hU).2.symm⟩

private theorem Wcard (lin : Linear Q) (hE : E Q F = {T,U}) (ne : T ≠ U)
    (cT : T.card = 3) (cU : U.card = 3) (meet : (T ∩ U).Nonempty) : (T ∪ U).card = 5 := by
  obtain ⟨hT,hU⟩ := outer_mem hE
  have tQ := (mem_erase.mp (mem_filter.mp hT).1).2
  have uQ := (mem_erase.mp (mem_filter.mp hU).1).2
  have le := lin T tQ U uQ ne
  have hi := card_pos.mpr meet
  have eq := card_union_add_card_inter T U
  omega

private theorem Vcard (cF : F.card = 5) (w : (T ∪ U).card = 5)
    (dis : Disjoint F (T ∪ U)) : (V F T U).card = 3 := by
  rw [V,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
    card_union_of_disjoint dis,cF,w]

private theorem out_star (hx : x ∉ F) :
    m24_star (A Q F) x ∪ m24_star (E Q F) x = m24_star Q x := by
  ext L
  have p : L ∈ A Q F ∪ E Q F ↔ L ∈ Q.erase F := by
    change L ∈ m24_anchored Q F ∪ m24_exterior Q F ↔ _
    rw [(m24_split_around Q F).1]
  constructor
  · intro hm
    rcases mem_union.mp hm with a | b
    · obtain ⟨la,xl⟩ := mem_filter.mp a
      exact mem_filter.mpr ⟨(mem_erase.mp (p.mp (mem_union_left _ la))).2,xl⟩
    · obtain ⟨le,xl⟩ := mem_filter.mp b
      exact mem_filter.mpr ⟨(mem_erase.mp (p.mp (mem_union_right _ le))).2,xl⟩
  · intro hm
    obtain ⟨hq,hxL⟩ := mem_filter.mp hm
    have nf : L ≠ F := fun e => hx (e ▸ hxL)
    exact mem_union.mpr ((mem_union.mp (p.mpr (mem_erase.mpr ⟨nf,hq⟩))).imp
      (fun a => mem_filter.mpr ⟨a,hxL⟩) (fun b => mem_filter.mpr ⟨b,hxL⟩))

private theorem out_arithmetic (h : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (cF : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4)
    (hE : E Q F = {T,U}) (cT : T.card = 3) (cU : U.card = 3) {x : Fin 13} (hx : x ∉ F) :
    p Q F x + t Q F x + q Q F x = 5 ∧ q Q F x + 2 * b Q F x = p Q F x + 2 := by
  let S := m24_star (A Q F) x
  let O := m24_star (E Q F) x
  have localRank (L : Line) (hL : L ∈ S) : 2 ≤ L.card ∧ L.card ≤ 4 :=
    rk L (mem_filter.mp (mem_filter.mp hL).1).1
  have cnt := m24_sum_rank localRank (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at cnt
  have cardS : S.card = 5 := m24_outside_card h hF cF hx
  change S.card = p Q F x + t Q F x + q Q F x at cnt
  have wa := m24_sum_rank localRank (fun k => k - 1)
  change _ = p Q F x * 1 + t Q F x * 2 + q Q F x * 3 at wa
  have wo : ∑ L ∈ O, (L.card - 1) = b Q F x * 2 := by
    have one (L : Line) (hL : L ∈ O) : L.card - 1 = 2 := by
      have m := (mem_filter.mp hL).1
      change L ∈ E Q F at m
      rw [hE] at m
      rcases mem_insert.mp m with rfl | m
      · rw [cT]
      · rw [mem_singleton.mp m,cU]
    rw [sum_congr rfl one,sum_const,nsmul_eq_mul,Nat.cast_id]
    rfl
  have dis : Disjoint S O := ((m24_split_around Q F).2.mono
    (filter_subset _ _) (filter_subset _ _))
  have eq := sum_union dis (f := fun L : Line => L.card - 1)
  have hc := EFLLeeg15.graadL h x
  change (∑ L ∈ m24_star Q x, (L.card - 1)) = 12 at hc
  change ∑ L ∈ m24_star (A Q F) x ∪ m24_star (E Q F) x, (L.card - 1) = _ at eq
  rw [out_star hx,hc] at eq
  change 12 = (∑ L ∈ S, (L.card - 1)) + ∑ L ∈ O, (L.card - 1) at eq
  rw [wa,wo] at eq
  omega

private theorem quads_anchored (cF : F.card = 5)
    (hE : E Q F = {T,U}) (cT : T.card = 3) (cU : U.card = 3) : D Q ⊆ A Q F := by
  intro L hL
  obtain ⟨lQ,cL⟩ := mem_filter.mp hL
  have ne : L ≠ F := fun e => by rw [e,cF] at cL; contradiction
  have m : L ∈ A Q F ∪ E Q F := by
    change L ∈ m24_anchored Q F ∪ m24_exterior Q F
    rw [(m24_split_around Q F).1]
    exact mem_erase.mpr ⟨ne,lQ⟩
  rcases mem_union.mp m with a | ext
  · exact a
  · rw [hE] at ext
    rcases mem_insert.mp ext with rfl | ext
    · rw [cT] at cL; contradiction
    · rw [mem_singleton.mp ext,cU] at cL; contradiction

private theorem quad_row (da : D Q ⊆ A Q F) (x : Fin 13) :
    m24_rowRank (A Q F) x 4 = m24_star (D Q) x := by
  ext L
  constructor
  · intro h
    obtain ⟨a,c⟩ := mem_filter.mp h
    obtain ⟨b,xL⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp b).1).2,c⟩,xL⟩
  · intro h
    obtain ⟨d,xL⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨da d,xL⟩,(mem_filter.mp d).2⟩

private theorem V_quad_min (h : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (cF : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4)
    (hE : E Q F = {T,U}) (cT : T.card = 3) (cU : U.card = 3) {x : Fin 13} (hx : x ∈ V F T U) :
    2 ≤ (m24_star (D Q) x).card := by
  obtain ⟨_,hs⟩ := mem_sdiff.mp hx
  obtain ⟨nx,nw⟩ := not_or.mp (fun h => hs (mem_union.mpr h))
  have zero : b Q F x = 0 := by
    have nt : x ∉ T := fun ht => nw (mem_union_left _ ht)
    have nu : x ∉ U := fun hu => nw (mem_union_right _ hu)
    simp [b,m24_star,hE,nt,nu]
  have eq := (out_arithmetic h hF cF rk hE cT cU nx).2
  rw [zero] at eq
  change (m24_rowRank (A Q F) x 4).card + 2 * 0 = p Q F x + 2 at eq
  rw [← quad_row (quads_anchored cF hE cT cU) x]
  omega

private theorem each_quad_V (lin : Linear Q) (D3 : (D Q).card = 3)
    {V : Line} (v3 : V.card = 3) (v2 : ∀ x ∈ V, 2 ≤ (m24_star (D Q) x).card) :
    ∀ L ∈ D Q, (L ∩ V).card = 2 := by
  have two (L : Line) (hL : L ∈ D Q) : 2 ≤ (L ∩ V).card := by
    by_contra small
    have e := card_sdiff_add_card_inter V L
    rw [inter_comm V L,v3] at e
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (V \ L).card by omega)
    have full (z : Fin 13) (hz : z ∈ V \ L) : m24_star (D Q) z = (D Q).erase L := by
      have inc : m24_star (D Q) z ⊆ (D Q).erase L := by
        intro M hM
        obtain ⟨hM,zm⟩ := mem_filter.mp hM
        exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hz).2 (e ▸ zm),hM⟩
      have d2 : ((D Q).erase L).card = 2 := by rw [card_erase_of_mem hL,D3]
      have := v2 z (mem_sdiff.mp hz).1
      exact eq_of_subset_of_card_le inc (by omega)
    have d2 : ((D Q).erase L).card = 2 := by rw [card_erase_of_mem hL,D3]
    obtain ⟨M,N,diff,eq⟩ := card_eq_two.mp d2
    have hm : M ∈ (D Q).erase L := eq ▸ mem_insert_self _ _
    have hn : N ∈ (D Q).erase L := eq ▸ mem_insert_of_mem (mem_singleton_self _)
    have shared (P : Line) (hp : P ∈ (D Q).erase L) : x ∈ P ∧ y ∈ P := by
      have m1 : P ∈ m24_star (D Q) x := (full x hx).symm ▸ hp
      have m2 : P ∈ m24_star (D Q) y := (full y hy).symm ▸ hp
      exact ⟨(mem_filter.mp m1).2,(mem_filter.mp m2).2⟩
    have hM := shared M hm
    have hN := shared N hn
    have incl : ({x,y} : Line) ⊆ M ∩ N := insert_subset (mem_inter.mpr ⟨hM.1,hN.1⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨hM.2,hN.2⟩))
    have cap := card_le_card incl
    rw [card_pair ne] at cap
    have both := lin M (mem_filter.mp (mem_erase.mp hm).2).1
      N (mem_filter.mp (mem_erase.mp hn).2).1 diff
    omega
  intro L hL
  have low := two L hL
  by_contra h2
  have all : L ∩ V = V := eq_of_subset_of_card_le inter_subset_right (by omega)
  have hc : ((D Q).erase L).card = 2 := by rw [card_erase_of_mem hL,D3]
  obtain ⟨M,hM⟩ := card_pos.mp (show 0 < ((D Q).erase L).card by rw [hc]; decide)
  obtain ⟨ne,mD⟩ := mem_erase.mp hM
  have sub : M ∩ V ⊆ M ∩ L := by
    intro x hx
    obtain ⟨hm,hv⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨hm,(mem_inter.mp (all ▸ hv)).1⟩
  have hi := lin M (mem_filter.mp mD).1 L (mem_filter.mp hL).1 ne
  have lowM := two M mD
  have b := card_le_card sub
  omega

private theorem shared_V {V : Line} (v3 : V.card = 3)
    (each : ∀ L ∈ D Q, (L ∩ V).card = 2) {L M : Line} (hL : L ∈ D Q) (hM : M ∈ D Q) :
    ∃ x ∈ V, x ∈ L ∧ x ∈ M := by
  have size := card_union_add_card_inter (L ∩ V) (M ∩ V)
  have cap := card_le_card (union_subset (inter_subset_right : L ∩ V ⊆ V) (inter_subset_right : M ∩ V ⊆ V))
  rw [each L hL, each M hM] at size
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((L ∩ V) ∩ (M ∩ V)).card by omega)
  obtain ⟨hL,hM⟩ := mem_inter.mp hx
  exact ⟨x,(mem_inter.mp hL).2,(mem_inter.mp hL).1,(mem_inter.mp hM).1⟩

private theorem quad_cover_size (h : EFLLeeg15.Lineair Q) (D3 : (D Q).card = 3)
    {V X : Line} (v3 : V.card = 3) (sep : Disjoint V X)
    (vquad : ∀ L ∈ D Q, (L ∩ V).card = 2) (each : ∀ L ∈ D Q, (L ∩ X).card = 1) :
    (X ∩ hitD Q).card = 3 := by
  have apart : (D Q : Set Line).PairwiseDisjoint (fun L => L ∩ X) := by
    intro L hL M hM ne
    change L ∈ D Q at hL
    change M ∈ D Q at hM
    obtain ⟨x,hx,xL,xM⟩ := shared_V v3 vquad hL hM
    apply disjoint_left.mpr
    intro y hyl hym
    obtain ⟨yL,yX⟩ := mem_inter.mp hyl
    have nxy : x ≠ y := fun eq => disjoint_left.mp sep (eq ▸ hx) yX
    exact ne (EFLLeeg15.uniekL h (mem_filter.mp hL).1 (mem_filter.mp hM).1
      nxy xL yL xM (mem_inter.mp hym).1)
  have e : X ∩ hitD Q = (D Q).biUnion (fun L => L ∩ X) := by
    ext x
    simp only [hitD,mem_inter,mem_biUnion,id_eq]
    exact ⟨fun ⟨hx,L,hL,hl⟩ => ⟨L,hL,hl,hx⟩,fun ⟨L,hL,hl,hx⟩ => ⟨hx,L,hL,hl⟩⟩
  rw [e,card_biUnion apart,sum_congr rfl each,sum_const,D3]
  rfl

private theorem quad_F (lin : Linear Q) (hF : F ∈ Q)
    (da : D Q ⊆ A Q F) {L : Line} (hL : L ∈ D Q) : (L ∩ F).card = 1 := by
  have hl := mem_filter.mp (da hL)
  have ne := (mem_erase.mp hl.1).1
  obtain ⟨x,xl,xf⟩ := not_disjoint_iff.mp hl.2
  have pos := card_pos.mpr ⟨x,mem_inter.mpr ⟨xl,xf⟩⟩
  have upper := lin L (mem_filter.mp hL).1 F hF ne
  omega

private theorem quad_W (sep : Disjoint F (T ∪ U))
    (vquad : ∀ L ∈ D Q, (L ∩ (V F T U)).card = 2)
    (fquad : ∀ L ∈ D Q, (L ∩ F).card = 1) {L : Line} (hL : L ∈ D Q) :
    (L ∩ (T ∪ U)).card = 1 := by
  have e := card_sdiff_add_card_inter L (F ∪ (T ∪ U))
  have eq : L \ (F ∪ (T ∪ U)) = L ∩ V F T U := by
    ext x
    simp [V]
  rw [eq,vquad L hL,inter_union_distrib_left,card_union_of_disjoint
    (sep.mono inter_subset_right inter_subset_right),fquad L hL] at e
  have := (mem_filter.mp hL).2
  omega

private def Nonpairs (Q : Family) : Family := Q.filter (fun L => 3 ≤ L.card)

private theorem in_star (hF : F ∈ Q) (hx : x ∈ F) :
    (m24_star Q x).card = (m24_star (A Q F) x).card + 1 := by
  have eq : (m24_star Q x).erase F = m24_star (A Q F) x := by
    ext L
    simp only [A,m24_star,m24_anchored,mem_erase,mem_filter]
    constructor
    · rintro ⟨ne,⟨lQ,xL⟩⟩
      exact ⟨⟨⟨ne,lQ⟩,fun d => disjoint_left.mp d xL hx⟩,xL⟩
    · rintro ⟨⟨⟨ne,lQ⟩,_⟩,xL⟩
      exact ⟨ne,lQ,xL⟩
  have h : F ∈ m24_star Q x := mem_filter.mpr ⟨hF,hx⟩
  rw [← eq,card_erase_of_mem h]
  have := card_pos.mpr ⟨F,h⟩
  omega

private theorem out_star_count (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q)
    (cF : F.card = 5) {x : Fin 13} (hx : x ∉ F) :
    (m24_star Q x).card = 5 + b Q F x := by
  have dis : Disjoint (m24_star (A Q F) x) (m24_star (E Q F) x) :=
    (m24_split_around Q F).2.mono (filter_subset _ _) (filter_subset _ _)
  have e := card_union_of_disjoint dis
  rw [out_star hx] at e
  change _ = (m24_star (m24_anchored Q F) x).card + b Q F x at e
  rw [m24_outside_card g hF cF hx] at e
  exact e

private theorem pair_star (cF : F.card = 5) (hE : E Q F = {T,U})
    (cT : T.card = 3) (cU : U.card = 3) (x : Fin 13) :
    m24_atRank (m24_star Q x) 2 = m24_rowRank (A Q F) x 2 := by
  ext L
  constructor
  · intro l
    obtain ⟨hL,cL⟩ := mem_filter.mp l
    obtain ⟨lQ,xL⟩ := mem_filter.mp hL
    have ne : L ≠ F := fun e => by rw [e,cF] at cL; contradiction
    have fill : L ∈ A Q F ∪ E Q F := by
      change L ∈ m24_anchored Q F ∪ m24_exterior Q F
      rw [(m24_split_around Q F).1]
      exact mem_erase.mpr ⟨ne,lQ⟩
    rcases mem_union.mp fill with a | b
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨a,xL⟩,cL⟩
    · rw [hE] at b
      rcases mem_insert.mp b with rfl | b
      · rw [cT] at cL; contradiction
      · rw [mem_singleton.mp b,cU] at cL; contradiction
  · intro l
    obtain ⟨hL,cL⟩ := mem_filter.mp l
    obtain ⟨a,xL⟩ := mem_filter.mp hL
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp a).1).2,xL⟩,cL⟩

private theorem remove_pairs_point (size : ∀ L ∈ Q, 2 ≤ L.card) (cF : F.card = 5)
    (hE : E Q F = {T,U}) (cT : T.card = 3) (cU : U.card = 3) (x : Fin 13) :
    (m24_star (Nonpairs Q) x).card + p Q F x = (m24_star Q x).card := by
  let P := m24_atRank (m24_star Q x) 2
  let N := m24_star (Nonpairs Q) x
  have sep : Disjoint P N := by
    rw [disjoint_left]
    intro L hP hN
    have c := (mem_filter.mp hP).2
    have g := (mem_filter.mp (mem_filter.mp hN).1).2
    omega
  have union : P ∪ N = m24_star Q x := by
    ext L
    simp only [P,N,m24_atRank,m24_star,Nonpairs,mem_union,mem_filter]
    constructor
    · exact fun h => h.elim (fun h => h.1) (fun h => ⟨h.1.1,h.2⟩)
    · rintro ⟨lQ,xL⟩
      have lo := size L lQ
      by_cases eq : L.card = 2
      · exact Or.inl ⟨⟨lQ,xL⟩,eq⟩
      · exact Or.inr ⟨⟨lQ,by omega⟩,xL⟩
  have e := card_union_of_disjoint sep
  rw [union,show P = _ from pair_star cF hE cT cU x,Nat.add_comm] at e
  exact e.symm

private theorem has_outer (hE : E Q F = {T,U}) (x : Fin 13) (hb : 0 < b Q F x) : x ∈ T ∪ U := by
  obtain ⟨L,hL⟩ := card_pos.mp hb
  obtain ⟨hL,hx⟩ := mem_filter.mp hL
  change L ∈ E Q F at hL
  rw [hE] at hL
  rcases mem_insert.mp hL with rfl | hu
  · exact mem_union_left _ hx
  · exact mem_union_right _ (mem_singleton.mp hu ▸ hx)

private theorem outside_np (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (cF : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4)
    (hE : E Q F = {T,U}) (cT : T.card = 3) (cU : U.card = 3) {x : Fin 13} (hx : x ∉ F) :
    (m24_star (Nonpairs Q) x).card ≤ 6 ∧
      (x ∉ Good Q T U → (m24_star (Nonpairs Q) x).card ≤ 5) := by
  have h1 := remove_pairs_point g.size cF hE cT cU x
  rw [out_star_count g hF cF hx] at h1
  have h2 := (out_arithmetic g hF cF rk hE cT cU hx).2
  constructor
  · by_cases zero : b Q F x = 0 <;> omega
  · intro no
    by_cases zero : b Q F x = 0
    · omega
    · have w := has_outer hE x (by omega)
      have hd : x ∈ hitD Q := by
        by_contra n
        exact no (mem_sdiff.mpr ⟨w,n⟩)
      obtain ⟨L,hL,xL⟩ := mem_biUnion.mp hd
      have m : L ∈ m24_star (D Q) x := mem_filter.mpr ⟨hL,xL⟩
      have qm := card_pos.mpr ⟨L,m⟩
      have eq := quad_row (quads_anchored cF hE cT cU) x
      rw [← eq] at qm
      change 0 < q Q F x at qm
      omega

private theorem inside_np (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (cF : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4)
    (hE : E Q F = {T,U}) (cT : T.card = 3) (cU : U.card = 3) {x : Fin 13} (hx : x ∈ F) :
    (m24_star (Nonpairs Q) x).card ≤ 5 ∧
      (x ∉ Clear Q F → (m24_star (Nonpairs Q) x).card ≤ 4) := by
  have h1 := remove_pairs_point g.size cF hE cT cU x
  rw [in_star hF hx] at h1
  obtain ⟨row,weight⟩ := m24_row_arithmetic g hF cF rk hx
  change (m24_star (A Q F) x).card = p Q F x + t Q F x + q Q F x at row
  change p Q F x + 2*t Q F x + 3*q Q F x = 8 at weight
  constructor
  · omega
  · intro no
    have hd : x ∈ hitD Q := by
      by_contra n
      exact no (mem_sdiff.mpr ⟨hx,n⟩)
    obtain ⟨L,hL,xL⟩ := mem_biUnion.mp hd
    have m : L ∈ m24_star (D Q) x := mem_filter.mpr ⟨hL,xL⟩
    have qm := card_pos.mpr ⟨L,m⟩
    rw [← quad_row (quads_anchored cF hE cT cU) x] at qm
    change 0 < q Q F x at qm
    omega

private theorem all_deg7 (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (cF : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4)
    (hE : E Q F = {T,U}) (ne : T ≠ U) (p5 : count Q 2 ≤ 5) (x : Fin 13) :
    (m24_star Q x).card ≤ 7 := by
  by_cases hx : x ∈ F
  · obtain ⟨r,w⟩ := m24_row_arithmetic g hF cF rk hx
    have inc : m24_rowRank (A Q F) x 2 ⊆ m24_atRank Q 2 := by
      intro L hL
      exact mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp
        (mem_filter.mp (mem_filter.mp hL).1).1).1).2,(mem_filter.mp hL).2⟩
    have le := (card_le_card inc).trans p5
    change p Q F x ≤ 5 at le
    change (m24_star (A Q F) x).card = p Q F x + t Q F x + q Q F x at r
    change p Q F x + 2*t Q F x + 3*q Q F x = 8 at w
    rw [in_star hF hx]
    omega
  · have le := card_le_card (filter_subset (fun L => x ∈ L) (E Q F))
    change b Q F x ≤ (E Q F).card at le
    rw [hE,card_pair ne] at le
    rw [out_star_count g hF cF hx]
    omega

private theorem neighbor_upper {A : Family} {L : Line} (hL : L ∈ A) :
    (EFLCritical.neighbors A L).card ≤ ∑ x ∈ L, ((m24_star A x).card - 1) := by
  have inc : EFLCritical.neighbors A L ⊆ L.biUnion (fun x => (m24_star A x).erase L) := by
    intro M hM
    obtain ⟨hM,x,hx⟩ := mem_filter.mp hM
    exact mem_biUnion.mpr ⟨x,(mem_inter.mp hx).1,mem_erase.mpr
      ⟨(mem_erase.mp hM).1,mem_filter.mpr ⟨(mem_erase.mp hM).2,(mem_inter.mp hx).2⟩⟩⟩
  have b := (card_le_card inc).trans card_biUnion_le
  have e : (∑ x ∈ L, ((m24_star A x).erase L).card) = ∑ x ∈ L, ((m24_star A x).card - 1) :=
    sum_congr rfl (fun x hx => card_erase_of_mem (show L ∈ m24_star A x from mem_filter.mpr ⟨hL,hx⟩))
  rwa [e] at b

private theorem neighbors_mono {A B : Family} {L : Line} (sub : A ⊆ B) :
    EFLCritical.neighbors A L ⊆ EFLCritical.neighbors B L := by
  intro M hM
  obtain ⟨he,hm⟩ := mem_filter.mp hM
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp he).1,sub (mem_erase.mp he).2⟩,hm⟩

private theorem split_triple (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q)
    {L : Line} (la : L ∈ A Q F) (cL : L.card = 3) :
    ∃ x ∈ F, ∃ y ∉ F, ∃ z ∉ F, y ≠ z ∧ L = {x,y,z} := by
  obtain ⟨le,hit⟩ := mem_filter.mp la
  obtain ⟨nf,lQ⟩ := mem_erase.mp le
  obtain ⟨x,xl,xf⟩ := not_disjoint_iff.mp hit
  have cap := g.linear L lQ F hF nf
  have eq : L ∩ F = {x} := by
    symm
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨xl,xf⟩))
      (by simpa using cap)
  have ws := card_sdiff_add_card_inter L F
  rw [eq,card_singleton,cL] at ws
  obtain ⟨y,z,ne,e⟩ := card_eq_two.mp (show (L \ F).card = 2 by omega)
  have hy : y ∈ L \ F := e ▸ mem_insert_self _ _
  have hz : z ∈ L \ F := e ▸ mem_insert_of_mem (mem_singleton_self _)
  refine ⟨x,xf,y,(mem_sdiff.mp hy).2,z,(mem_sdiff.mp hz).2,ne,?_⟩
  ext u
  constructor
  · intro hu
    by_cases huf : u ∈ F
    · have hM : u ∈ L ∩ F := mem_inter.mpr ⟨hu,huf⟩
      rw [eq,mem_singleton] at hM
      exact mem_insert.mpr (Or.inl hM)
    · have hM : u ∈ L \ F := mem_sdiff.mpr ⟨hu,huf⟩
      rw [e] at hM
      exact mem_insert_of_mem hM
  · intro hu
    rcases mem_insert.mp hu with rfl | hu
    · exact xl
    · rcases mem_insert.mp hu with rfl | hz'
      · exact (mem_sdiff.mp hy).1
      · exact mem_singleton.mp hz' ▸ (mem_sdiff.mp hz).1

private def mixed (Q : Family) (F T U : Line) (x : Fin 13) : Family :=
  (m24_rowRank (A Q F) x 3).filter (fun L => (L ∩ Good Q T U).Nonempty)

private def bothGood (Q : Family) (T U : Line) : Family :=
  Q.filter (fun L => 2 ≤ (L ∩ Good Q T U).card)

private theorem mixed_bound (g : EFLLeeg15.Lineair Q) (dis : Disjoint F (T ∪ U))
    (good2 : (Good Q T U).card ≤ 2) {x : Fin 13} (hx : x ∈ F) :
    (mixed Q F T U x).card ≤ 2 := by
  let S := mixed Q F T U x
  have witness : ∀ L ∈ S, ∃ y ∈ Good Q T U, y ∈ L := by
    intro L hL
    obtain ⟨y,hy⟩ := (mem_filter.mp hL).2
    exact ⟨y,(mem_inter.mp hy).2,(mem_inter.mp hy).1⟩
  choose! pick hp using witness
  have h : S.card ≤ (Good Q T U).card := by
    apply card_le_card_of_injOn pick
    · exact fun L hL => (hp L hL).1
    · intro L hL M hM eq
      obtain ⟨hA,hxL⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hL).1).1
      obtain ⟨mA,hxM⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hM).1).1
      have lq := (mem_erase.mp (mem_filter.mp hA).1).2
      have mq := (mem_erase.mp (mem_filter.mp mA).1).2
      have ne : x ≠ pick L := fun e => disjoint_left.mp dis (e ▸ hx) (mem_sdiff.mp (hp L hL).1).1
      exact EFLLeeg15.uniekL g lq mq ne hxL (hp L hL).2 hxM (eq ▸ (hp M hM).2)
  exact h.trans good2

private theorem both_bound (g : EFLLeeg15.Lineair Q) (good2 : (Good Q T U).card ≤ 2) :
    (bothGood Q T U).card ≤ 1 := by
  by_contra hb
  obtain ⟨L,hL,M,hM,ne⟩ := one_lt_card.mp (show 1 < (bothGood Q T U).card by omega)
  obtain ⟨lQ,cL⟩ := mem_filter.mp hL
  obtain ⟨mQ,cM⟩ := mem_filter.mp hM
  have lsub : L ∩ Good Q T U ⊆ Good Q T U := inter_subset_right
  have msub : M ∩ Good Q T U ⊆ Good Q T U := inter_subset_right
  have xL := eq_of_subset_of_card_le lsub (good2.trans cL)
  have xM := eq_of_subset_of_card_le msub (good2.trans cM)
  have low := card_le_card lsub
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < (Good Q T U).card by omega)
  exact ne (EFLLeeg15.uniekL g lQ mQ ab
    (mem_inter.mp (xL ▸ ha)).1 (mem_inter.mp (xL ▸ hb)).1
    (mem_inter.mp (xM ▸ ha)).1 (mem_inter.mp (xM ▸ hb)).1)

private theorem close_coverage (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cover : Covers Q) (hF : F ∈ Q) (cF : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4) (p5 : count Q 2 ≤ 5)
    (q3 : count Q 4 = 3) (hE : E Q F = {T,U}) (ne : T ≠ U)
    (cT : T.card = 3) (cU : U.card = 3) (meet : (T ∩ U).Nonempty) :
    EFLCritical.Colorable Q 13 := by
  let g : EFLLeeg15.Lineair Q := ⟨size,lin,cover⟩
  have d3 : (D Q).card = 3 := q3
  have da := quads_anchored cF hE cT cU
  have w5 := Wcard lin hE ne cT cU meet
  have sep := disjoint_W hE
  have v3 := Vcard cF w5 sep
  have twoV := each_quad_V lin d3 v3 (fun _ hx => V_quad_min g hF cF rk hE cT cU hx)
  have sepF : Disjoint (V F T U) F := disjoint_left.mpr
    (fun x hv hf => (mem_sdiff.mp hv).2 (mem_union_left _ hf))
  have sepW : Disjoint (V F T U) (T ∪ U) := disjoint_left.mpr
    (fun x hv hw => (mem_sdiff.mp hv).2 (mem_union_right _ hw))
  have fquad (L : Line) (hL : L ∈ D Q) : (L ∩ F).card = 1 := quad_F lin hF da hL
  have wquad (L : Line) (hL : L ∈ D Q) : (L ∩ (T ∪ U)).card = 1 :=
    quad_W sep twoV fquad hL
  have good2 : (Good Q T U).card ≤ 2 := by
    have e := card_sdiff_add_card_inter (T ∪ U) (hitD Q)
    rw [quad_cover_size g d3 v3 sepW twoV wquad,w5] at e
    change (Good Q T U).card + 3 = 5 at e
    omega
  have clear2 : (Clear Q F).card ≤ 2 := by
    have e := card_sdiff_add_card_inter F (hitD Q)
    rw [quad_cover_size g d3 v3 sepF twoV fquad,cF] at e
    change (Clear Q F).card + 3 = 5 at e
    omega
  let C := (Clear Q F).biUnion (mixed Q F T U)
  have c4 : C.card ≤ 4 := by
    have d (x : Fin 13) (hx : x ∈ Clear Q F) : (mixed Q F T U x).card ≤ 2 :=
      mixed_bound g sep good2 (mem_sdiff.mp hx).1
    have b := (card_biUnion_le (s := Clear Q F) (t := mixed Q F T U)).trans (sum_le_sum d)
    rw [sum_const,nsmul_eq_mul,Nat.cast_id] at b
    change C.card ≤ _ at b
    omega
  let Y := bothGood Q T U
  have c1 : Y.card ≤ 1 := both_bound g good2
  by_contra bad
  obtain ⟨H, sub, badH, _, critical⟩ := EFLCritical.critical_core Q bad
  have nonpairs : H ⊆ Nonpairs Q := by
    intro L hL
    refine mem_filter.mpr ⟨sub hL,?_⟩
    by_contra no
    have lo := size L (sub hL)
    have c2 : L.card = 2 := by omega
    have ns := neighbors_mono (L := L) sub
    have b := (card_le_card ns).trans (neighbor_upper (sub hL))
    have weights (x : Fin 13) (_ : x ∈ L) : (m24_star Q x).card - 1 ≤ 6 := by
      have := all_deg7 g hF cF rk hE ne p5 x
      omega
    have cap := sum_le_sum weights
    rw [sum_const,c2] at cap
    change _ ≤ 12 at cap
    have deg := critical L hL
    omega
  have hard_triple {L : Line} (hL : L ∈ H) (aL : L ∈ A Q F) (cL : L.card = 3) :
      L ∈ C ∪ Y := by
    obtain ⟨x,hx,y,hy,z,hz,neYZ,e⟩ := split_triple g hF aL cL
    have yz (p : Fin 13) (hp : p ∉ F) : x ≠ p := fun h => hp (h ▸ hx)
    have nxY := yz y hy
    have nxZ := yz z hz
    have npL := nonpairs hL
    have b := (card_le_card (neighbors_mono (L := L) nonpairs)).trans (neighbor_upper npL)
    rw [e,sum_insert (by simp [nxY,nxZ]),sum_insert (by simpa using neYZ),sum_singleton] at b
    have low := critical L hL
    rw [e] at low
    have ax := inside_np g hF cF rk hE cT cU hx
    have ay := outside_np g hF cF rk hE cT cU hy
    have az := outside_np g hF cF rk hE cT cU hz
    by_cases cl : x ∈ Clear Q F
    · have meet : (L ∩ Good Q T U).Nonempty := by
        by_contra no
        have ny : y ∉ Good Q T U := fun yes => no ⟨y,mem_inter.mpr ⟨by simp [e],yes⟩⟩
        have nz : z ∉ Good Q T U := fun yes => no ⟨z,mem_inter.mpr ⟨by simp [e],yes⟩⟩
        have sy := ay.2 ny
        have sz := az.2 nz
        omega
      exact mem_union_left _ (mem_biUnion.mpr ⟨x,cl,mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨aL,by simp [e]⟩,cL⟩,meet⟩⟩)
    · have sx := ax.2 cl
      have yesY : y ∈ Good Q T U := by
        by_contra no
        have sy := ay.2 no
        omega
      have yesZ : z ∈ Good Q T U := by
        by_contra no
        have sz := az.2 no
        omega
      have s : ({y,z} : Line) ⊆ L ∩ Good Q T U := insert_subset
        (mem_inter.mpr ⟨by simp [e],yesY⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨by simp [e],yesZ⟩))
      have c := card_le_card s
      rw [card_pair neYZ] at c
      exact mem_union_right _ (mem_filter.mpr ⟨sub hL,c⟩)
  have incl : H ⊆ insert F (D Q ∪ (({T,U} : Family) ∪ (C ∪ Y))) := by
    intro L hL
    by_cases lf : L = F
    · subst L
      exact mem_insert_self _ _
    have fill : L ∈ A Q F ∪ E Q F := by
      change L ∈ m24_anchored Q F ∪ m24_exterior Q F
      rw [(m24_split_around Q F).1]
      exact mem_erase.mpr ⟨lf,sub hL⟩
    rcases mem_union.mp fill with a | b
    · have hi := (rk L (mem_filter.mp a).1).2
      have low := (mem_filter.mp (nonpairs hL)).2
      have c : L.card = 3 ∨ L.card = 4 := by omega
      rcases c with c3 | c4
      · exact mem_insert_of_mem (mem_union_right _ (mem_union_right _ (hard_triple hL a c3)))
      · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨sub hL,c4⟩))
    · rw [hE] at b
      exact mem_insert_of_mem (mem_union_right _ (mem_union_left _ b))
  have a1 := card_le_card incl
  have a2 := card_insert_le F (D Q ∪ (({T,U} : Family) ∪ (C ∪ Y)))
  have a3 := card_union_le (D Q) (({T,U} : Family) ∪ (C ∪ Y))
  have a4 := card_union_le ({T,U} : Family) (C ∪ Y)
  have a5 := card_union_le C Y
  rw [card_pair ne] at a4
  have large := EFLCritical.lt_card_of_bad H badH
  omega

/-- Handles the only exterior-weight-four case not settled by reserving
disjoint exterior lines. -/
theorem m24_two_intersecting_exterior_triples_colorable (size : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : Linear Q) (cover : Covers Q) (hF : F ∈ Q) (cF : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4) (p5 : count Q 2 ≤ 5)
    (q3 : count Q 4 = 3) (hE : m24_exterior Q F = {T,U}) (ne : T ≠ U)
    (cT : T.card = 3) (cU : U.card = 3) (meet : (T ∩ U).Nonempty) :
    EFL13Completion.Colorable Q := by
  obtain ⟨c,bound,proper⟩ := close_coverage size lin cover hF cF rk p5 q3 hE ne cT cU meet
  refine ⟨fun L => ⟨c L.val,bound _ L.property⟩, ?_⟩
  intro L M ne meet eq
  obtain ⟨x,hx,hy⟩ := meet
  exact proper _ L.property _ M.property (fun e => ne (Subtype.ext e))
    ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩ (congrArg Fin.val eq)

theorem m24_p5_t15_q3_f1_colorable (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cover : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (p5 : count Q 2 = 5) (t15 : count Q 3 = 15) (q3 : count Q 4 = 3) (f1 : count Q 5 = 1) :
    EFL13Completion.Colorable Q := by
  obtain ⟨F,hF⟩ := card_eq_one.mp f1
  obtain ⟨hQ,cF⟩ := mem_filter.mp (hF ▸ mem_singleton_self F)
  have rk (L : Line) (hL : L ∈ Q.erase F) : 2 ≤ L.card ∧ L.card ≤ 4 := by
    obtain ⟨ne,hQ⟩ := mem_erase.mp hL
    refine ⟨size L hQ, ?_⟩
    have := cap L hQ
    by_contra hn
    have hm : L ∈ Q.filter (fun L => L.card = 5) := mem_filter.mpr ⟨hQ,by omega⟩
    rw [hF,mem_singleton] at hm
    exact ne hm
  have rem (k : Nat) (ne : k ≠ 5) : (m24_atRank (Q.erase F) k).card = count Q k := by
    change _ = (Q.filter (fun L => L.card = k)).card
    congr 1
    ext L
    by_cases eq : L = F
    · subst L
      simp [m24_atRank,cF,Ne.symm ne]
    · simp [m24_atRank,eq]
  have budget : ∑ L ∈ Q.erase F, (L.card - 1) = 44 := by
    rw [m24_sum_rank rk (fun k => k - 1),rem 2 (by decide),rem 3 (by decide),rem 4 (by decide),p5,t15,q3]
  rcases m24_colour_or_two_exterior_triples size lin cover hQ cF rk budget (by omega) (by omega) with
    done | ⟨T,U,ne,cT,cU,meet,hE⟩
  · exact done
  · exact m24_two_intersecting_exterior_triples_colorable size lin cover hQ cF rk
      (by omega) q3 hE ne cT cU meet

end EFL13Geometry
