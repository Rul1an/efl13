module
public import EFL13.M33Three.TripleEnergy
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry Finset
variable {Q : Family} {X Y T : Line}

def near (Q : Family) (T : Line) := tri Q \ away Q T
theorem near_iff : T ∈ near Q X ↔ T ∈ tri Q ∧ (X ∩ T).Nonempty := by
  simp only [near,away,mem_sdiff,mem_filter,← card_pos,Nat.pos_iff_ne_zero]
  tauto

theorem near_card (lin : Linear Q) (t : count Q 3 = 13) (reg : ∀ p, degree Q p = 3)
    (ht : T ∈ tri Q) : (away Q T).card = 6 ∧ (near Q T).card = 7 := by
  have eq := hits_exact lin ht
  simp only [reg,sum_const,smul_eq_mul,(mem_filter.mp ht).2,t] at eq
  have sub : away Q T ⊆ tri Q := filter_subset _ _
  rw [near,card_sdiff_of_subset sub]
  change (tri Q).card = 13 at t
  omega

theorem choose_pair (lin : Linear Q) (t : count Q 3 = 13) (reg : ∀ p, degree Q p = 3) :
    ∃ X ∈ tri Q, ∃ Y ∈ tri Q, (X ∩ Y).card = 0 ∧
      ∃ Z ∈ tri Q, Z ≠ X ∧ Z ≠ Y ∧ X ∈ near Q Z ∧ Y ∈ near Q Z := by
  have ct : (tri Q).card = 13 := t
  obtain ⟨X,hx⟩ := card_pos.mp (show 0 < (tri Q).card by omega)
  have nx := near_card lin t reg hx
  obtain ⟨Y,hy⟩ := card_pos.mp (show 0 < (away Q X).card by omega)
  obtain ⟨yt,dis⟩ := mem_filter.mp hy
  have ny := near_card lin t reg yt
  have small := card_union_le (away Q X) (away Q Y)
  obtain ⟨Z,hz,notin⟩ := exists_mem_notMem_of_card_lt_card
    (show (away Q X ∪ away Q Y).card < (tri Q).card by omega)
  have xz := mem_sdiff.mpr ⟨hz,fun hh => notin (mem_union_left (away Q Y) hh)⟩
  have yz := mem_sdiff.mpr ⟨hz,fun hh => notin (mem_union_right (away Q X) hh)⟩
  have za := (near_iff.mp (show Z ∈ near Q X from xz)).2
  have zb := (near_iff.mp (show Z ∈ near Q Y from yz)).2
  refine ⟨X,hx,Y,yt,dis,Z,hz,?_,?_,near_iff.mpr ⟨hx,?_⟩,near_iff.mpr ⟨yt,?_⟩⟩
  · intro eq
    rw [eq,inter_comm] at zb
    have := card_pos.mpr zb
    omega
  · intro eq
    rw [eq] at za
    have := card_pos.mpr za
    omega
  · rwa [inter_comm]
  · rwa [inter_comm]

def support (Q : Family) (p : Fin 13) := ((tri Q).filter (p ∈ ·)).biUnion id

theorem seven (lin : Linear Q) (reg : ∀ p, degree Q p = 3) (p : Fin 13) :
    (support Q p).card = 7 := by
  let S := (tri Q).filter (p ∈ ·)
  have sn : S.card = 3 := reg p
  have size (L) (h : L ∈ S) : (L.erase p).card = 2 := by
    obtain ⟨lt,pl⟩ := mem_filter.mp h
    rw [card_erase_of_mem pl,(mem_filter.mp lt).2]
  have dis (L) (h : L ∈ S) (M) (j : M ∈ S) (ne : L ≠ M) : Disjoint (L.erase p) (M.erase p) :=
    EFL13M33Three.punctured_disjoint lin p (mem_filter.mp (mem_filter.mp h).1).1
      (mem_filter.mp (mem_filter.mp j).1).1 (mem_filter.mp h).2 (mem_filter.mp j).2 ne
  obtain ⟨Z,hz⟩ := card_pos.mp (show 0 < S.card by omega)
  have eq : (support Q p).erase p = S.biUnion (fun L => L.erase p) := by
    ext x; simp only [support,S,mem_erase,mem_biUnion,id_eq]; grind
  have pin : p ∈ support Q p := mem_biUnion.mpr ⟨Z,hz,(mem_filter.mp hz).2⟩
  have same := congrArg Finset.card eq
  rw [card_erase_of_mem pin,card_biUnion dis,sum_congr rfl size,sum_const,smul_eq_mul,sn] at same
  omega

/-- Two closed parts after deleting two triples cannot both be nonempty.
Each would contain a seven-point star. -/
theorem spread (lin : Linear Q) (reg : ∀ p, degree Q p = 3)
    (hx : X ∈ tri Q) (hy : Y ∈ tri Q) {S : Family}
    (closed : ∀ A ∈ S, A ≠ X → A ≠ Y → near Q A ⊆ S)
    (ht : T ∈ tri Q) (st : T ∈ S) (tx : T ≠ X) (ty : T ≠ Y)
    {Z : Line} (hz : Z ∈ tri Q) (zx : Z ≠ X) (zy : Z ≠ Y) : Z ∈ S := by
  have outside (A : Line) (ha : A ∈ tri Q) (ax : A ≠ X) (ay : A ≠ Y) :
      ∃ p ∈ A, p ∉ X ∧ p ∉ Y := by
    have cx := lin A (mem_filter.mp ha).1 X (mem_filter.mp hx).1 ax
    have cy := lin A (mem_filter.mp ha).1 Y (mem_filter.mp hy).1 ay
    have less := card_union_le (A ∩ X) (A ∩ Y)
    have ca := (mem_filter.mp ha).2
    obtain ⟨p,hp,no⟩ := exists_mem_notMem_of_card_lt_card
      (show (A ∩ X ∪ A ∩ Y).card < A.card by omega)
    simp only [mem_union,mem_inter,hp,true_and] at no
    exact ⟨p,hp,not_or.mp no⟩
  obtain ⟨p,pt,px,py⟩ := outside T ht tx ty
  obtain ⟨q,qz,qx,qy⟩ := outside Z hz zx zy
  have cover := card_union_add_card_inter (support Q p) (support Q q)
  rw [seven lin reg p,seven lin reg q] at cover
  have top : (support Q p ∪ support Q q).card ≤ 13 := card_le_univ _
  obtain ⟨x,hx'⟩ := card_pos.mp (show 0 < (support Q p ∩ support Q q).card by omega)
  obtain ⟨a,b⟩ := mem_inter.mp hx'
  obtain ⟨A,ha,xa⟩ := mem_biUnion.mp a
  obtain ⟨B,hb,xb⟩ := mem_biUnion.mp b
  obtain ⟨aq,pa⟩ := mem_filter.mp ha
  obtain ⟨bq,qb⟩ := mem_filter.mp hb
  have sa := closed T st tx ty (near_iff.mpr ⟨aq,⟨p,mem_inter.mpr ⟨pt,pa⟩⟩⟩)
  have sb := closed A sa (fun e => px (e ▸ pa)) (fun e => py (e ▸ pa))
    (near_iff.mpr ⟨bq,⟨x,mem_inter.mpr ⟨xa,xb⟩⟩⟩)
  exact closed B sb (fun e => qx (e ▸ qb)) (fun e => qy (e ▸ qb))
    (near_iff.mpr ⟨hz,⟨q,mem_inter.mpr ⟨qb,qz⟩⟩⟩)
end EFL13M33Three.Outside.Regular
