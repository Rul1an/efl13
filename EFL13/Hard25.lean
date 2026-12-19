module
public import EFL13.Buiten25
@[expose] public section

namespace EFL13M25
open Finset EFL13Geometry
variable {Q : Family} {F T U : Line}

private def V (F T U : Line) : Line := univ \ (F ∪ (T ∪ U))
private def D (Q : Family) : Family := m24_atRank Q 4
private def hitD (Q : Family) : Line := (D Q).biUnion id
private def Good (Q : Family) (T U : Line) : Line := (T ∪ U) \ hitD Q
private def Clear (Q : Family) (F : Line) : Line := F \ hitD Q
namespace EflAux0005
def E (Q : Family) (F : Line) := m24_exterior Q F
def A (Q : Family) (F : Line) := m24_anchored Q F
end EflAux0005
open EflAux0005 (E A)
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

private theorem quad_F (lin : Linear Q) (hF : F ∈ Q)
    (da : D Q ⊆ A Q F) {L : Line} (hL : L ∈ D Q) : (L ∩ F).card = 1 := by
  have hl := mem_filter.mp (da hL)
  have ne := (mem_erase.mp hl.1).1
  obtain ⟨x,xl,xf⟩ := not_disjoint_iff.mp hl.2
  have pos := card_pos.mpr ⟨x,mem_inter.mpr ⟨xl,xf⟩⟩
  have upper := lin L (mem_filter.mp hL).1 F hF ne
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
    {x : Fin 13} (hx : x ∈ F) :
    (mixed Q F T U x).card ≤ (Good Q T U).card := by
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
  exact h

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

private theorem quad_sum (da : D Q ⊆ A Q F) (lin : Linear Q) (hF : F ∈ Q)
    (d4 : (D Q).card = 4) :
    (∑ x ∈ F, (m24_star (D Q) x).card) = 4 ∧
    (∑ x ∈ univ \ F, (m24_star (D Q) x).card) = 12 := by
  have swap (S : Line) : (∑ x ∈ S, (m24_star (D Q) x).card) =
      ∑ L ∈ D Q, (S ∩ L).card := by
    simp only [m24_star, card_filter, sum_comm (s := S) (t := D Q)]
    refine sum_congr rfl fun L _ => ?_
    rw [← card_filter,filter_mem_eq_inter]
  constructor
  · rw [swap, sum_congr rfl (fun L hL => by rw [inter_comm,quad_F lin hF da hL]), sum_const]
    simpa using d4
  · rw [swap]
    have eq (L : Line) (hL : L ∈ D Q) : ((univ \ F) ∩ L).card = 3 := by
      have e := card_sdiff_add_card_inter L F
      have c := (mem_filter.mp hL).2
      have iq := quad_F lin hF da hL
      have sets : (univ \ F) ∩ L = L \ F := by ext x; simp [and_comm]
      rw [sets]
      omega
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,d4]
    decide

private theorem quad_pair_budget (g : EFLLeeg15.Lineair Q) (d4 : (D Q).card = 4) :
    (∑ x : Fin 13, ((m24_star (D Q) x).card).choose 2) ≤ 6 := by
  let S (x : Fin 13) := (m24_star (D Q) x).powersetCard 2
  have apart : (↑(univ : Line) : Set (Fin 13)).PairwiseDisjoint S := by
    intro x _ y _ ne
    apply disjoint_left.mpr
    intro B bx byy
    obtain ⟨L,M,neLM,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp bx).2
    have lx := (mem_powersetCard.mp bx).1 (mem_insert_self _ _)
    have mx := (mem_powersetCard.mp bx).1 (mem_insert_of_mem (mem_singleton_self _))
    have ly := (mem_powersetCard.mp byy).1 (mem_insert_self _ _)
    have my := (mem_powersetCard.mp byy).1 (mem_insert_of_mem (mem_singleton_self _))
    exact neLM (EFLLeeg15.uniekL g (mem_filter.mp (mem_filter.mp lx).1).1
      (mem_filter.mp (mem_filter.mp mx).1).1 ne
      (mem_filter.mp lx).2 (mem_filter.mp ly).2
      (mem_filter.mp mx).2 (mem_filter.mp my).2)
  have incl : (univ : Line).biUnion S ⊆ (D Q).powersetCard 2 := by
    intro B bB
    obtain ⟨x,_,bx⟩ := mem_biUnion.mp bB
    obtain ⟨sub,bc⟩ := mem_powersetCard.mp bx
    exact mem_powersetCard.mpr ⟨sub.trans (filter_subset _ _),bc⟩
  have bound := card_le_card incl
  rw [card_biUnion apart,card_powersetCard,d4] at bound
  norm_num [S,card_powersetCard,show Nat.choose 4 2 = 6 by decide] at bound ⊢
  exact bound

private theorem good_clear_budget (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (cF : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4) (d4 : (D Q).card = 4)
    (hE : E Q F = {T,U}) (ne : T ≠ U) (cT : T.card = 3) (cU : U.card = 3)
    (meet : (T ∩ U).Nonempty) :
    (Good Q T U).card ≤ 2 ∧ ((Good Q T U).card = 2 → (Clear Q F).card ≤ 1) := by
  let W := T ∪ U
  let Z := V F T U
  let n (x : Fin 13) := (m24_star (D Q) x).card
  let cost (x : Fin 13) := (n x).choose 2
  let B := W ∩ hitD Q
  have da := quads_anchored cF hE cT cU
  have sep := disjoint_W hE
  have w5 : W.card = 5 := Wcard g.linear hE ne cT cU meet
  have z3 : Z.card = 3 := Vcard cF w5 sep
  have wz : W ∪ Z = univ \ F := by
    ext x
    have sx : x ∈ W → x ∉ F := fun hw hf => disjoint_left.mp sep hf hw
    simp only [Z,V,W,mem_union,mem_sdiff,mem_univ,true_and] at *
    tauto
  have dz : Disjoint W Z := disjoint_left.mpr fun x hw hz =>
    (mem_sdiff.mp hz).2 (mem_union_right _ hw)
  have df : Disjoint F (univ \ F) := disjoint_sdiff
  obtain ⟨fq,oq⟩ := quad_sum da g.linear hF d4
  have ec : (∑ x ∈ W, n x) + (∑ x ∈ Z, n x) = 12 := by
    rw [← sum_union dz,wz]
    exact oq
  have cp := quad_pair_budget g d4
  change (∑ x : Fin 13, cost x) ≤ 6 at cp
  rw [← union_sdiff_of_subset (subset_univ F),sum_union df,← wz,sum_union dz] at cp
  have n4 (x : Fin 13) : n x ≤ 4 := (card_le_card (filter_subset _ _)).trans d4.le
  have pos (x : Fin 13) : 0 < n x ↔ x ∈ hitD Q := by
    simp only [n,card_pos,m24_star,hitD,nonempty_def,mem_filter,mem_biUnion,id_eq]
  have zlo (x : Fin 13) (hz : x ∈ Z) : 2 ≤ n x := by
    exact V_quad_min g hF cF rk hE cT cU hz
  have s6 : 6 ≤ ∑ x ∈ Z, n x := by
    have h := sum_le_sum (s := Z) zlo
    rw [sum_const,nsmul_eq_mul,z3] at h
    exact h
  have cz : 2 * (∑ x ∈ Z, n x) ≤ (∑ x ∈ Z, cost x) + 9 := by
    have h : ∑ x ∈ Z, 2 * n x ≤ ∑ x ∈ Z, (cost x + 3) := by
      apply sum_le_sum
      intro x hx
      have lo := zlo x hx
      have hi := n4 x
      change 2 * n x ≤ (n x).choose 2 + 3
      interval_cases n x <;> decide
    rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,z3] at h
    exact h
  have cw : (∑ x ∈ W, n x) ≤ (∑ x ∈ W, cost x) + B.card := by
    have h : ∑ x ∈ W, n x ≤ ∑ x ∈ W, (cost x + if x ∈ hitD Q then 1 else 0) := by
      apply sum_le_sum
      intro x _
      have hi := n4 x
      by_cases yes : x ∈ hitD Q
      · have pn := (pos x).2 yes
        simp only [yes,ite_true,cost]
        interval_cases n x <;> decide
      · have zz : n x = 0 := by have a := (pos x).not.mpr yes; omega
        simp [yes,zz,cost]
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at h
    exact h
  have gc : (Good Q T U).card + B.card = 5 := by
    exact (card_sdiff_add_card_inter W (hitD Q)).trans w5
  have le : (∑ x ∈ F, cost x) + (Good Q T U).card ≤ 2 := by omega
  refine ⟨by omega,fun yes => ?_⟩
  have czero : ∑ x ∈ F, cost x = 0 := by omega
  have one (x : Fin 13) (hx : x ∈ F) : n x ≤ 1 := by
    have b := single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hx
    rw [czero] at b
    change (n x).choose 2 ≤ 0 at b
    have hi := n4 x
    interval_cases n x <;> first | decide | exact absurd b (by decide)
  have e : (∑ x ∈ F, n x) = (F ∩ hitD Q).card := by
    calc
      _ = ∑ x ∈ F, (if x ∈ hitD Q then 1 else 0) := by
        apply sum_congr rfl
        intro x hx
        have b := one x hx
        by_cases hit : x ∈ hitD Q
        · have pn := (pos x).2 hit
          simp [hit,show n x = 1 by omega]
        · have nz := (pos x).not.mpr hit
          simp [hit,show n x = 0 by omega]
      _ = _ := by
        rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
  have c := card_sdiff_add_card_inter F (hitD Q)
  change (Clear Q F).card + (F ∩ hitD Q).card = F.card at c
  change (∑ x ∈ F, n x) = 4 at fq
  omega

private theorem split_pair (hL : L ∈ A Q F) (lin : Linear Q) (hF : F ∈ Q)
    (c2 : L.card = 2) : ∃ x ∈ F, ∃ y ∉ F, L = {x,y} := by
  obtain ⟨x,hxL,hxF⟩ := not_disjoint_iff.mp (mem_filter.mp hL).2
  obtain ⟨ne,lq⟩ := mem_erase.mp (mem_filter.mp hL).1
  obtain ⟨a,d,neAD,eq⟩ := card_eq_two.mp c2
  have one := lin L lq F hF ne
  have u (y : Fin 13) (neXY : y ≠ x) (hyL : y ∈ L) : y ∉ F := by
    intro hyF
    have sub : ({y,x} : Line) ⊆ L ∩ F :=
      insert_subset (mem_inter.mpr ⟨hyL,hyF⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxL,hxF⟩))
    have b := card_le_card sub
    rw [card_pair neXY] at b
    omega
  rw [eq,mem_insert,mem_singleton] at hxL
  rcases hxL with rfl | rfl
  · exact ⟨x,hxF,d,u d neAD.symm (by simp [eq]),eq⟩
  · exact ⟨x,hxF,a,u a neAD (by simp [eq]),eq.trans (pair_comm _ _)⟩

private theorem through_center_pairs (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (cF : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4) {o : Fin 13}
    (xo : o ∉ F) (p8 : count Q 2 ≤ 8) (twoO : 2 ≤ p Q F o) {x : Fin 13} (hx : x ∈ F) :
    (m24_star Q x).card ≤ 8 := by
  let R := m24_rowRank (A Q F) x 2
  let S := m24_rowRank (A Q F) o 2
  obtain ⟨L,hL,M,hM,ne⟩ := one_lt_card.mp (show 1 < S.card by exact twoO)
  have no (i : Line) (hi : i ∈ S) : i ∉ R → i ∈ m24_atRank Q 2 \ R := by
    obtain ⟨a,c⟩ := mem_filter.mp hi
    have iq := (mem_erase.mp (mem_filter.mp (mem_filter.mp a).1).1).2
    exact fun n => mem_sdiff.mpr ⟨mem_filter.mpr ⟨iq,c⟩,n⟩
  have outside : (m24_atRank Q 2 \ R).Nonempty := by
    by_cases lx : L ∈ R
    · have mx : M ∉ R := by
        intro mx
        have h := EFLLeeg15.uniekL g
          (mem_erase.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp lx).1).1).1).2
          (mem_erase.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp mx).1).1).1).2
          (show x ≠ o from fun e => xo (e ▸ hx)) (mem_filter.mp (mem_filter.mp lx).1).2
          (mem_filter.mp (mem_filter.mp hL).1).2 (mem_filter.mp (mem_filter.mp mx).1).2
          (mem_filter.mp (mem_filter.mp hM).1).2
        exact ne h
      exact ⟨M,no M hM mx⟩
    · exact ⟨L,no L hL lx⟩
  have sub : R ⊆ m24_atRank Q 2 := by
    intro L hL
    obtain ⟨a,c⟩ := mem_filter.mp hL
    exact mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp (mem_filter.mp a).1).1).2,c⟩
  have eq := card_sdiff_of_subset sub
  have positive := card_pos.mpr outside
  change _ = count Q 2 - p Q F x at eq
  have a := m24_row_arithmetic g hF cF rk hx
  have e := in_star hF hx
  change (m24_star (A Q F) x).card = p Q F x + t Q F x + q Q F x ∧
    p Q F x + 2 * t Q F x + 3 * q Q F x = 8 at a
  omega

private theorem central_pair_bound (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (cF : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4)
    {H : Family} (sub : H ⊆ Q) {o x : Fin 13} (xo : o ∉ F) (hx : x ∈ F)
    (L : Line) (hL : L ∈ H) (eq : L = {x,o})
    (keep : ∀ M ∈ H, M.card = 2 → x ∈ M → o ∈ M) :
    (m24_star H x).card ≤ 5 := by
  have ne : x ≠ o := fun e => xo (e ▸ hx)
  have c2 : L.card = 2 := by rw [eq,card_pair ne]
  have la : L ∈ A Q F := by
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_,sub hL⟩,?_⟩
    · intro e; rw [e,cF] at c2; omega
    · intro dis
      exact disjoint_left.mp dis (by simp [eq]) hx
  have r : 1 ≤ p Q F x := card_pos.mpr ⟨L,mem_filter.mpr ⟨mem_filter.mpr ⟨la,by simp [eq]⟩,c2⟩⟩
  have inc : m24_star H x ⊆ insert L (m24_star (Nonpairs Q) x) := by
    intro M hM
    obtain ⟨mh,mx⟩ := mem_filter.mp hM
    have c := g.size M (sub mh)
    by_cases m2 : M.card = 2
    · have mo := keep M mh m2 mx
      exact mem_insert.mpr (Or.inl (EFLLeeg15.uniekL g (sub mh) (sub hL) ne mx mo
        (by simp [eq]) (by simp [eq])))
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_filter.mpr ⟨sub mh,by omega⟩,mx⟩)
  have rNP : (m24_star (Nonpairs Q) x).card ≤ 4 := by
    have dis : Disjoint (m24_rowRank (A Q F) x 2) (m24_star (Nonpairs Q) x) := by
      apply disjoint_left.mpr
      intro M m1 m2
      have c := (mem_filter.mp m1).2
      have d := (mem_filter.mp (mem_filter.mp m2).1).2
      omega
    have union : m24_rowRank (A Q F) x 2 ∪ m24_star (Nonpairs Q) x ⊆ m24_star Q x := by
      intro M hm
      rcases mem_union.mp hm with a | b
      · obtain ⟨a,mx⟩ := mem_filter.mp (mem_filter.mp a).1
        exact mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp a).1).2,mx⟩
      · obtain ⟨a,mx⟩ := mem_filter.mp b
        exact mem_filter.mpr ⟨(mem_filter.mp a).1,mx⟩
    have bb := card_le_card union
    rw [card_union_of_disjoint dis,in_star hF hx] at bb
    have aa := m24_row_arithmetic g hF cF rk hx
    change (m24_star (A Q F) x).card = p Q F x + t Q F x + q Q F x ∧
      p Q F x + 2 * t Q F x + 3 * q Q F x = 8 at aa
    change p Q F x + _ ≤ _ at bb
    omega
  exact (card_le_card inc).trans ((card_insert_le _ _).trans (by omega))

private theorem peel_pairs_two_triples (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (cF : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4) (p8 : count Q 2 ≤ 8)
    (hE : E Q F = {T,U}) (ne : T ≠ U) (cT : T.card = 3) (cU : U.card = 3)
    (meet : (T ∩ U).Nonempty) {H : Family} (sub : H ⊆ Q)
    (crit : ∀ L ∈ H, 13 ≤ (EFLCritical.neighbors H L).card) : H ⊆ Nonpairs Q := by
  obtain ⟨o,ho⟩ := meet
  have tx := (mem_inter.mp ho).1
  have ux := (mem_inter.mp ho).2
  have sep := disjoint_W hE
  have xo : o ∉ F := fun hf => disjoint_left.mp sep hf (mem_union_left _ tx)
  have both : b Q F o = 2 := by
    unfold b m24_star
    rw [hE,filter_insert,ite_eq_left tx,filter_singleton,ite_eq_left ux,card_pair ne]
  have ag := out_arithmetic g hF cF rk hE cT cU xo
  have po : 2 ≤ p Q F o := by omega
  have apart (y : Fin 13) (hy : y ≠ o) : b Q F y ≤ 1 := by
    have extq := outer_mem hE
    have et := (mem_erase.mp (mem_filter.mp extq.1).1).2
    have eu := (mem_erase.mp (mem_filter.mp extq.2).1).2
    have no : ¬ (y ∈ T ∧ y ∈ U) := fun h =>
      ne (EFLLeeg15.uniekL g et eu hy h.1 tx h.2 ux)
    by_cases ty : y ∈ T <;> by_cases uy : y ∈ U
    · exact (no ⟨ty,uy⟩).elim
    all_goals unfold b m24_star; rw [hE,filter_insert,filter_singleton]; simp [ty,uy]
  have anchor2 (L : Line) (lq : L ∈ Q) (c2 : L.card = 2) : L ∈ A Q F := by
    have neF : L ≠ F := fun e => by rw [e,cF] at c2; omega
    have m : L ∈ A Q F ∪ E Q F := by
      change L ∈ m24_anchored Q F ∪ m24_exterior Q F
      rw [(m24_split_around Q F).1]
      exact mem_erase.mpr ⟨neF,lq⟩
    rcases mem_union.mp m with a | b
    · exact a
    · rw [hE,mem_insert,mem_singleton] at b
      rcases b with rfl | rfl <;> omega
  have away (L : Line) (hL : L ∈ H) (c2 : L.card = 2) : o ∈ L := by
    obtain ⟨x,hx,y,hy,eq⟩ := split_pair (anchor2 L (sub hL) c2) g.linear hF c2
    by_cases hyO : y = o
    · simp [eq,hyO]
    · exfalso
      have nx : x ≠ y := fun e => hy (e ▸ hx)
      have bound := (card_le_card (neighbors_mono (L := L) sub)).trans (neighbor_upper (sub hL))
      rw [eq,sum_insert (by simpa using nx),sum_singleton] at bound
      have ax := through_center_pairs g hF cF rk xo p8 po hx
      have ay := out_star_count g hF cF hy
      have ey := apart y hyO
      have c := crit L hL
      rw [eq] at c
      omega
  intro L hL
  refine mem_filter.mpr ⟨sub hL,?_⟩
  by_contra no
  have c2 : L.card = 2 := by have lo := g.size L (sub hL); omega
  obtain ⟨x,hx,y,hy,eq⟩ := split_pair (anchor2 L (sub hL) c2) g.linear hF c2
  have h := away L hL c2
  rw [eq,mem_insert,mem_singleton] at h
  have e : y = o := (h.resolve_left (fun ne => xo (ne ▸ hx))).symm
  subst y
  have nx : x ≠ o := fun n => xo (n ▸ hx)
  have bound := neighbor_upper hL
  rw [eq,sum_insert (by simpa using nx),sum_singleton] at bound
  have ax := central_pair_bound g hF cF rk sub xo hx L hL eq (fun M m c _ => away M m c)
  have ay := out_star_count g hF cF xo
  have byy : (m24_star H o).card ≤ (m24_star Q o).card :=
    card_le_card (filter_subset_filter _ sub)
  have c := crit L hL
  rw [eq] at c
  omega

private theorem close_coverage (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cover : Covers Q) (hF : F ∈ Q) (cF : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4) (p8 : count Q 2 ≤ 8)
    (q4 : count Q 4 = 4) (hE : E Q F = {T,U}) (ne : T ≠ U)
    (cT : T.card = 3) (cU : U.card = 3) (meet : (T ∩ U).Nonempty) :
    EFLCritical.Colorable Q 13 := by
  let g : EFLLeeg15.Lineair Q := ⟨size,lin,cover⟩
  have d4 : (D Q).card = 4 := q4
  have sep := disjoint_W hE
  obtain ⟨good2,clear1⟩ := good_clear_budget g hF cF rk d4 hE ne cT cU meet
  let C := (Clear Q F).biUnion (mixed Q F T U)
  have c5 : C.card ≤ 5 := by
    have d (x : Fin 13) (hx : x ∈ Clear Q F) :
        (mixed Q F T U x).card ≤ (Good Q T U).card :=
      mixed_bound g sep (mem_sdiff.mp hx).1
    have b := (card_biUnion_le (s := Clear Q F) (t := mixed Q F T U)).trans (sum_le_sum d)
    rw [sum_const,nsmul_eq_mul,Nat.cast_id] at b
    change C.card ≤ _ at b
    by_cases h : (Good Q T U).card = 2
    · have l := clear1 h
      rw [h] at b
      omega
    · have l : (Clear Q F).card ≤ 5 := (card_le_card sdiff_subset).trans cF.le
      have m : (Good Q T U).card ≤ 1 := by omega
      exact b.trans ((Nat.mul_le_mul l m).trans (by decide))
  let Y := bothGood Q T U
  have c1 : Y.card ≤ 1 := both_bound g good2
  by_contra bad
  obtain ⟨H, sub, badH, _, critical⟩ := EFLCritical.critical_core Q bad
  have nonpairs := peel_pairs_two_triples g hF cF rk p8 hE ne cT cU meet sub critical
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
theorem two_intersecting_exterior_triples_colorable (size : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : Linear Q) (cover : Covers Q) (hF : F ∈ Q) (cF : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4) (p8 : count Q 2 ≤ 8)
    (q4 : count Q 4 = 4) (hE : m24_exterior Q F = {T,U}) (ne : T ≠ U)
    (cT : T.card = 3) (cU : U.card = 3) (meet : (T ∩ U).Nonempty) :
    EFL13Completion.Colorable Q := by
  obtain ⟨c,bound,proper⟩ := close_coverage size lin cover hF cF rk p8 q4 hE ne cT cU meet
  refine ⟨fun L => ⟨c L.val,bound _ L.property⟩, ?_⟩
  intro L M ne meet eq
  obtain ⟨x,hx,hy⟩ := meet
  exact proper _ L.property _ M.property (fun e => ne (Subtype.ext e))
    ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩ (congrArg Fin.val eq)

theorem four_exterior_pairs_star_colorable (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (cF : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4) (p8 : count Q 2 ≤ 8)
    (anchoredCol : EFLCritical.Colorable (A Q F) 12) {o : Fin 13}
    (cE : (E Q F).card = 4) (star : ∀ L ∈ E Q F, L.card = 2 ∧ o ∈ L) :
    EFL13Completion.Colorable Q := by
  let A₀ := A Q F
  let E₀ := E Q F
  have split := m24_split_around Q F
  have get (L : Line) (lq : L ∈ Q) (ne : L ≠ F) : L ∈ A₀ ∪ E₀ := by
    change L ∈ m24_anchored Q F ∪ m24_exterior Q F
    rw [split.1]
    exact mem_erase.mpr ⟨ne,lq⟩
  have Esub : E₀ ⊆ Q := (filter_subset _ _).trans (erase_subset _ _)
  have ep : (m24_atRank A₀ 2).card ≤ 4 := by
    have incl : m24_atRank A₀ 2 ∪ E₀ ⊆ m24_atRank Q 2 := by
      intro L hL
      rcases mem_union.mp hL with a | e
      · obtain ⟨m,c⟩ := mem_filter.mp a
        exact mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp m).1).2,c⟩
      · exact mem_filter.mpr ⟨Esub e,(star L e).1⟩
    have e := card_le_card incl
    have dis : Disjoint (m24_atRank A₀ 2) E₀ := split.2.mono_left (filter_subset _ _)
    rw [card_union_of_disjoint dis] at e
    change _ + (E Q F).card ≤ count Q 2 at e
    omega
  have ax (x : Fin 13) (hx : x ∈ F) : (m24_star Q x).card ≤ 7 := by
    have a := m24_row_arithmetic g hF cF rk hx
    have e := in_star hF hx
    have p4 : p Q F x ≤ 4 :=
      (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans ep
    change (m24_star (A Q F) x).card = p Q F x + t Q F x + q Q F x ∧
      p Q F x + 2 * t Q F x + 3 * q Q F x = 8 at a
    omega
  have xo : o ∉ F := by
    obtain ⟨L,hL⟩ := card_pos.mp (show 0 < (E Q F).card by rw [cE]; decide)
    exact fun h => disjoint_left.mp (mem_filter.mp hL).2 (star L hL).2 h
  have away (y : Fin 13) (hy : y ≠ o) : b Q F y ≤ 1 := by
    by_contra no
    obtain ⟨L,hL,M,hM,ne⟩ := one_lt_card.mp (show 1 < b Q F y by omega)
    obtain ⟨le,yl⟩ := mem_filter.mp hL
    obtain ⟨me,ym⟩ := mem_filter.mp hM
    exact ne (EFLLeeg15.uniekL g (Esub le) (Esub me) hy yl (star L le).2 ym (star M me).2)
  have eqo : m24_star E₀ o = E₀ := filter_true_of_mem (fun L hL => (star L hL).2)
  have bo : b Q F o = 4 := (congrArg Finset.card eqo).trans cE
  have po : 2 ≤ p Q F o := by
    let S := m24_star A₀ o
    have localRank (L : Line) (hL : L ∈ S) : 2 ≤ L.card ∧ L.card ≤ 4 :=
      rk L (mem_filter.mp (mem_filter.mp hL).1).1
    have cnt := m24_sum_rank localRank (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at cnt
    have ca : S.card = 5 := m24_outside_card g hF cF xo
    change S.card = p Q F o + t Q F o + q Q F o at cnt
    have wa := m24_sum_rank localRank (fun k => k - 1)
    change _ = p Q F o * 1 + t Q F o * 2 + q Q F o * 3 at wa
    have wo : ∑ L ∈ E₀, (L.card - 1) = 4 := by
      rw [sum_congr rfl (fun L hL => by rw [(star L hL).1]),sum_const]
      simpa using cE
    have dis : Disjoint S (m24_star E₀ o) :=
      split.2.mono (filter_subset _ _) (filter_subset _ _)
    have w := sum_union dis (f := fun L : Line => L.card - 1)
    have h := EFLLeeg15.graadL g o
    change (∑ L ∈ m24_star Q o, (L.card - 1)) = 12 at h
    change ∑ L ∈ m24_star (A Q F) o ∪ m24_star (E Q F) o, (L.card - 1) = _ at w
    rw [out_star xo,h,eqo,wo,wa] at w
    omega
  have col : EFLCritical.Colorable Q 13 := by
    by_contra bad
    obtain ⟨H, sub, badH, _, critical⟩ := EFLCritical.critical_core Q bad
    have atO (L : Line) (hL : L ∈ H) (al : L ∈ A₀) (c2 : L.card = 2) : o ∈ L := by
      obtain ⟨x,hx,y,hy,eq⟩ := split_pair al g.linear hF c2
      by_cases ye : y = o
      · simp [eq,ye]
      · exfalso
        have nx : x ≠ y := fun e => hy (e ▸ hx)
        have bound := (card_le_card (neighbors_mono (L := L) sub)).trans (neighbor_upper (sub hL))
        rw [eq,sum_insert (by simpa using nx),sum_singleton] at bound
        have h1 := ax x hx
        have h2 := out_star_count g hF cF hy
        have h3 := away y ye
        have c := critical L hL
        rw [eq] at c
        omega
    have no_anchor (L : Line) (hL : L ∈ H) (al : L ∈ A₀) : 3 ≤ L.card := by
      by_contra no
      have c2 : L.card = 2 := by have lo := g.size L (sub hL); omega
      obtain ⟨x,hx,y,hy,eq⟩ := split_pair al g.linear hF c2
      have mo := atO L hL al c2
      rw [eq,mem_insert,mem_singleton] at mo
      have v : y = o := (mo.resolve_left (fun e => xo (e ▸ hx))).symm
      subst y
      have nx : x ≠ o := fun e => xo (e ▸ hx)
      have bound := neighbor_upper hL
      rw [eq,sum_insert (by simpa using nx),sum_singleton] at bound
      have h1 := central_pair_bound g hF cF rk sub xo hx L hL eq (by
        intro M m cm xm
        have nf : M ≠ F := fun e => by rw [e,cF] at cm; omega
        rcases mem_union.mp (get M (sub m) nf) with a | e
        · exact atO M m a cm
        · exact (star M e).2)
      have h2 : (m24_star H o).card ≤ (m24_star Q o).card :=
        card_le_card (filter_subset_filter _ sub)
      have h3 := out_star_count g hF cF xo
      have c := critical L hL
      rw [eq] at c
      omega
    have co : (m24_star H o).card ≤ 7 := by
      let S := m24_rowRank A₀ o 2
      have sep : Disjoint S (m24_star H o) := by
        apply disjoint_left.mpr
        intro L sl hl
        obtain ⟨ss,c⟩ := mem_filter.mp sl
        have m := (mem_filter.mp ss).1
        have d := no_anchor L (mem_filter.mp hl).1 m
        omega
      have inc : S ∪ m24_star H o ⊆ m24_star Q o := by
        intro L l
        rcases mem_union.mp l with a | h
        · obtain ⟨m,y⟩ := mem_filter.mp (mem_filter.mp a).1
          exact mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp m).1).2,y⟩
        · exact mem_filter.mpr ⟨sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩
      have b := card_le_card inc
      rw [card_union_of_disjoint sep,out_star_count g hF cF xo,bo] at b
      change p Q F o + _ ≤ _ at b
      omega
    have incl : H ⊆ insert F A₀ := by
      intro L hL
      by_cases lf : L = F
      · exact mem_insert.mpr (Or.inl lf)
      rcases mem_union.mp (get L (sub hL) lf) with a | e
      · exact mem_insert_of_mem a
      · exfalso
        obtain ⟨c2,ol⟩ := star L e
        obtain ⟨x,y,nxy,eq⟩ := card_eq_two.mp c2
        rw [eq,mem_insert,mem_singleton] at ol
        have form : ∃ v, v ≠ o ∧ L = {o,v} := by
          rcases ol with rfl | rfl
          · exact ⟨y,nxy.symm,eq⟩
          · exact ⟨x,nxy,eq.trans (pair_comm _ _)⟩
        obtain ⟨v,nv,eq'⟩ := form
        have hv : v ∉ F := fun hv => disjoint_left.mp (mem_filter.mp e).2 (by simp [eq']) hv
        have h2 : (m24_star H v).card ≤ (m24_star Q v).card :=
          card_le_card (filter_subset_filter _ sub)
        have h3 := out_star_count g hF cF hv
        have h4 := away v nv
        have b := neighbor_upper hL
        rw [eq',sum_insert (by simpa using nv.symm),sum_singleton] at b
        have c := critical L hL
        rw [eq'] at c
        omega
    obtain ⟨c,cb,proper⟩ := anchoredCol
    let color := fun L : Line => if L = F then 12 else c L
    have hcol : EFLCritical.Colorable (insert F A₀) 13 := by
      refine ⟨color,?_,?_⟩
      · intro L hl
        rcases mem_insert.mp hl with rfl | a
        · simp [color]
        · by_cases eq : L = F
          · simp [color,eq]
          · simp only [color,eq,ite_false]
            exact (cb L a).trans (by decide)
      · intro L hl M hm ne meet
        by_cases le : L = F <;> by_cases me : M = F
        · exact (ne (le.trans me.symm)).elim
        · have u := cb M ((mem_insert.mp hm).resolve_left me)
          simp only [color,le,me,ite_true,ite_false]
          omega
        · have u := cb L ((mem_insert.mp hl).resolve_left le)
          simp only [color,le,me,ite_true,ite_false]
          omega
        · simpa only [color,le,me,ite_false] using
            proper L ((mem_insert.mp hl).resolve_left le) M ((mem_insert.mp hm).resolve_left me) ne meet
    exact badH (EFLCritical.restrict incl hcol)
  obtain ⟨c,cb,proper⟩ := col
  refine ⟨fun L => ⟨c L.val,cb _ L.property⟩, ?_⟩
  intro L M ne meet eq
  obtain ⟨x,hx,hy⟩ := meet
  exact proper _ L.property _ M.property (fun e => ne (Subtype.ext e))
    ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩ (congrArg Fin.val eq)

end EFL13M25
