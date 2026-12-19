module
public import EFL13.M33Three.ShortWalkSubcubic
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk
open EFL13Geometry EFL13Completion EFLFan Finset
variable {Q H R : Family} {x y : P}

theorem first_edge (lin : Linear Q) (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (low : ∀ p, 2 ≤ degree Q p) (hi : count Q 3 ≤ 12) (few : (high Q).card < 5) :
    ∃ x y : P, ({x,y} : Line) ∈ pairs Q ∧ degree Q x = 2 ∧ degree Q y = 2 := by
  let W := univ.filter fun p => degree Q p = 2
  have total : ∑ p : P, degree Q p = count Q 3 * 3 := by
    rw [incidence]
    simp only [univ_inter]
    have three (T : Line) (ht : T ∈ tri Q) : T.card = 3 := (mem_filter.mp ht).2
    rw [sum_congr rfl three,sum_const,smul_eq_mul]
    rfl
  have large : 6 ≤ W.card := by
    have le (p : P) (_ : p ∈ univ) :
        4 ≤ degree Q p + (if degree Q p = 3 then 1 else 0) +
          2 * (if degree Q p = 2 then 1 else 0) := by
      have := low p
      split <;> split <;> omega
    have sum := sum_le_sum le
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,sum_add_distrib,
      total,← mul_sum,← card_filter,← card_filter] at sum
    change 13*4 ≤ count Q 3 * 3 + (high Q).card + 2 * W.card at sum
    omega
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < W.card by omega)
  have dp := (mem_filter.mp hp).2
  have n := support_size lin p (by omega)
  obtain ⟨q,hq,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (support Q p).card < W.card by omega)
  have ne : p ≠ q := by
    rintro rfl
    obtain ⟨T,ht⟩ := card_pos.mp (show 0 < degree Q p by omega)
    exact out (mem_biUnion.mpr ⟨T,ht,(mem_filter.mp ht).2⟩)
  refine ⟨p,q,mem_filter.mpr ⟨(forced_pair lin cov ne).mpr ?_,by simp [ne]⟩,dp,(mem_filter.mp hq).2⟩
  rintro ⟨T,ht,pt,qt,ge⟩
  exact out (mem_biUnion.mpr ⟨T,mem_filter.mpr
    ⟨mem_filter.mpr ⟨ht,le_antisymm (cap _ ht) ge⟩,pt⟩,qt⟩)

theorem boost (fresh : ({x,y} : Line) ∉ H) (dx : d H x = 2) (dy : d H y = 2)
    (ne : x ≠ y) : (ready H).card + 2 ≤ (ready (insert {x,y} H)).card := by
  have nx : x ∉ ready H := fun h => by have := (mem_filter.mp h).2; omega
  have ny : y ∉ ready H := fun h => by have := (mem_filter.mp h).2; omega
  have incl : insert x (insert y (ready H)) ⊆ ready (insert {x,y} H) := by
    intro p hp
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [inc fresh]
    rcases mem_insert.mp hp with rfl|e
    · simp [dx]
    rcases mem_insert.mp e with rfl|m
    · simp [dy]
    rw [ite_eq_right (not_or.mpr ⟨fun h : p = x => nx (h ▸ m),fun h : p = y => ny (h ▸ m)⟩),Nat.add_zero]
    exact (mem_filter.mp m).2
  have h := card_le_card incl
  rw [card_insert_of_notMem (by simp [ne,nx]),card_insert_of_notMem ny] at h
  exact h

theorem start (pair : Pairs R) (dis : Disjoint H R) (room : Room H R)
    (empty : ∀ p, d R p ≠ 7) (many : 3 ≤ (ready H).card)
    (edge : ({x,y} : Line) ∈ R) (dx : d H x = 2) (dy : d H y = 2)
    (c : Line → Fin 6) (ok : Valid H c) :
    ∃ b : Line → Fin 13, Valid (H ∪ R) b ∧ ∀ T ∈ H, (b T).val = (c T).val := by
  have fresh : ({x,y} : Line) ∉ H := fun h => disjoint_left.mp dis h edge
  have ne : x ≠ y := by rintro rfl; have := pair _ edge; simp at this
  have inc' := boost fresh dx dy ne
  obtain ⟨u,hu,keep⟩ := paint c ok fresh (by omega)
  have apart : Disjoint (insert {x,y} H) (R.erase {x,y}) := by
    apply disjoint_left.mpr
    intro T mt mr
    obtain ⟨nt,r⟩ := mem_erase.mp mr
    exact disjoint_left.mp dis ((mem_insert.mp mt).resolve_left nt) r
  have fr : Framed (R.erase {x,y}) := by
    refine ⟨∅,⟨by simp,by simp,by simp⟩,x,y,?_⟩
    intro p dp _
    by_contra n
    have e := dec edge p
    rw [ite_eq_right n] at e
    exact empty p (by omega)
  obtain ⟨b,hb,k⟩ := walk (fun _ h => pair _ (mem_erase.mp h).2)
    apart (shift edge fresh room) fr (by omega) u hu
  have eq : insert {x,y} H ∪ R.erase {x,y} = H ∪ R := by
    rw [insert_union,← union_insert,insert_erase edge]
  rw [eq] at hb
  exact ⟨b,hb,fun T h => (k _ (mem_insert_of_mem h)).trans (congrArg Fin.val (keep T h))⟩
end EFL13M33Three.Outside.Regular.Walk
