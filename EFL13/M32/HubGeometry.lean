module
public import EFL13.EvenPairDegrees
public import EFL13.M27.Pairs
@[expose] public section

namespace EFL13M32Pairs
open Finset EFL13Geometry EFLThreeFivesM25
abbrev P (Q : Family) := Q.filter (·.card = 2)
abbrev T (Q : Family) := Q.filter (3 ≤ ·.card)

theorem split_degree {Q : Family} (g : EFLLeeg15.Lineair Q)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (x : Fin 13) :
    deg (P Q) x + 2 * deg (T Q) x = 12 := by
  let A := incident Q x
  have eq : ∑ L ∈ A, (L.card - 1) =
      (A.filter (·.card = 2)).card + 2 * (A.filter (3 ≤ ·.card)).card := by
    have split (L : Line) (hl : L ∈ A) :
        L.card - 1 = (if L.card = 2 then 1 else 0) + (if 3 ≤ L.card then 2 else 0) := by
      have lq := (mem_filter.mp hl).1
      have lo := g.size L lq
      have hi := cap L lq
      split_ifs <;> omega
    rw [sum_congr rfl split,sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const]
    simp [Nat.mul_comm]
  have reorder (f : Line → Prop) [DecidablePred f] :
      A.filter f = incident (Q.filter f) x := by simp [A,incident,filter_filter,and_comm]
  rw [reorder,reorder] at eq
  have tot : (∑ L ∈ A, (L.card - 1)) = 12 := EFLLeeg15.graadL g x
  exact eq.symm.trans tot

theorem total_degree {G : Family} (gp : PairGraph G) :
    (∑ x : Fin 13, deg G x) = 2 * G.card := by
  have e := EFLShortQuadNine.double_count G (fun _ => 1)
  have every (L : Line) (hl : L ∈ G) : (∑ _x ∈ L, 1) = 2 := by simpa using gp L hl
  rw [sum_congr rfl every,sum_const,nsmul_eq_mul,Nat.cast_id] at e
  simpa [deg,incident,EFLShortQuadNine.star,mul_comm] using e

theorem six_geometry {G : Family} (gp : PairGraph G) (nine : G.card = 9)
    (even : ∀ z, deg G z % 2 = 0) {x : Fin 13} (six : deg G x = 6) :
    (around G x).card = 6 ∧ (∀ y ∈ around G x, deg G y = 2) ∧
      ∀ y, y ≠ x → y ∉ around G x → deg G y = 0 := by
  let N := around G x
  have ns : N.card = 6 := (card_around gp x).trans six
  have low (y : Fin 13) (hy : y ∈ N) : 2 ≤ deg G y := by
    have ed : ({x,y} : Line) ∈ G := ((mem_filter.mp hy).2).2
    have pos : 0 < (incident G y).card :=
      card_pos.mpr ⟨{x,y},mem_filter.mpr ⟨ed,by simp⟩⟩
    change 0 < deg G y at pos
    have := even y
    omega
  have xn : x ∉ N := by simp [N,around]
  have up := sum_le_sum_of_subset (subset_univ (insert x N)) (f := deg G)
  rw [sum_insert xn,total_degree gp,nine,six] at up
  refine ⟨ns,?_,?_⟩
  · intro y hy
    have lo := sum_le_sum (s := N.erase y) (f := fun _ => 2)
      (fun z hz => low z (mem_of_mem_erase hz))
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem hy,ns] at lo
    have b := sum_erase_add N (deg G) hy
    have c := low y hy
    omega
  · intro y yx yn
    have no : y ∉ insert x N := fun h => (mem_insert.mp h).elim yx yn
    have b := sum_le_sum_of_subset (subset_univ (insert y (insert x N))) (f := deg G)
    rw [sum_insert no,sum_insert xn,total_degree gp,nine,six] at b
    have lo := sum_le_sum low
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,ns] at lo
    omega

theorem pair_neighbors {H : Family} {x y : Fin 13} (line : ({x,y} : Line) ∈ H) :
    (EFLCritical.neighbors H {x,y}).card + 2 ≤ deg H x + deg H y := by
  have inc : EFLCritical.neighbors H {x,y} ⊆
      (incident H x).erase {x,y} ∪ (incident H y).erase {x,y} := by
    intro L hL
    obtain ⟨er,z,hz⟩ := mem_filter.mp hL
    obtain ⟨zxy,zL⟩ := mem_inter.mp hz
    obtain ⟨ne,hH⟩ := mem_erase.mp er
    rcases mem_insert.mp zxy with rfl | hz
    · exact mem_union_left _ (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hH,zL⟩⟩)
    · obtain rfl := mem_singleton.mp hz
      exact mem_union_right _ (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hH,zL⟩⟩)
  have h := (card_le_card inc).trans (card_union_le _ _)
  have xh : {x,y} ∈ incident H x := mem_filter.mpr ⟨line,by simp⟩
  have yh : {x,y} ∈ incident H y := mem_filter.mpr ⟨line,by simp⟩
  rw [card_erase_of_mem xh,card_erase_of_mem yh] at h
  have xd : 0 < deg H x := card_pos.mpr ⟨_,xh⟩
  have yd : 0 < deg H y := card_pos.mpr ⟨_,yh⟩
  change _ ≤ deg H x - 1 + (deg H y - 1) at h
  omega

theorem deg_add {Q : Family} (g : EFLLeeg15.Lineair Q) (x : Fin 13) :
    deg Q x = deg (P Q) x + deg (T Q) x := by
  have e : (incident (P Q) x) ∪ (incident (T Q) x) = incident Q x := by
    ext L
    simp only [incident,mem_union,mem_filter]
    constructor
    · rintro (⟨⟨lq,_⟩,lx⟩ | ⟨⟨lq,_⟩,lx⟩) <;> exact ⟨lq,lx⟩
    · rintro ⟨lq,lx⟩
      have lo := g.size L lq
      by_cases eq : L.card = 2
      · exact Or.inl ⟨⟨lq,eq⟩,lx⟩
      · exact Or.inr ⟨⟨lq,by omega⟩,lx⟩
  have dis : Disjoint (incident (P Q) x) (incident (T Q) x) :=
    disjoint_left.mpr fun _ l r => by
      have := (mem_filter.mp (mem_filter.mp l).1).2
      have := (mem_filter.mp (mem_filter.mp r).1).2
      omega
  exact (congrArg card e).symm.trans (card_union_of_disjoint dis)

end EFL13M32Pairs
