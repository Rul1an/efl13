module
public import EFL13.M33Three.FiveMoves

@[expose] public section
namespace EFL13M33Three.TriFive
open Tri345 FourRepair EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside Outside.Regular FiveBoard
variable {Q H : Family} {T A B C : Line} {a b c k x y z : Fin 13} {g : Line → Fin 13}

def freq (Q : Family) (T : Line) (x : Point) := (through (away Q T) x).card

theorem freqSum (four : (away Q T).card = 4) (U : Line) :
    ∑ x ∈ U, freq Q T x ≤ 12 := by
  have bound (L) (h : L ∈ away Q T) :
      ∑ x ∈ U, (if x ∈ L then 1 else 0 : Nat) ≤ 3 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact (card_le_card (show U.filter (fun x => x ∈ L) ⊆ L from
      fun _ hx => (mem_filter.mp hx).2)).trans_eq (mem_filter.mp (mem_filter.mp h).1).2
  have eq (x) : freq Q T x = ∑ L ∈ away Q T, (if x ∈ L then 1 else 0 : Nat) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  simp_rw [eq]
  rw [sum_comm]
  exact (sum_le_sum bound).trans (by simp [four])

theorem freqPair (lin : Linear Q) (four : (away Q T).card = 4) (ne : x ≠ y) :
    freq Q T x + freq Q T y ≤ 5 := by
  let X := through (away Q T) x
  let Y := through (away Q T) y
  have le : (X ∪ Y).card ≤ (away Q T).card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have small : (X ∩ Y).card ≤ 1 := by
    apply card_le_one.mpr
    intro L l M m
    by_contra d
    have both (K) (k : K ∈ X ∩ Y) : K ∈ Q ∧ ({x,y} : Line) ⊆ K := by
      obtain ⟨p,q⟩ := mem_inter.mp k
      exact ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp p).1).1).1,
        insert_subset (mem_filter.mp p).2 (singleton_subset_iff.mpr (mem_filter.mp q).2)⟩
    have low := (card_le_card (subset_inter (both L l).2 (both M m).2)).trans
      (lin _ (both L l).1 _ (both M m).1 d)
    rw [card_pair ne] at low
    omega
  have := card_union_add_card_inter X Y
  change X.card + Y.card ≤ 5
  omega

theorem overlap (lin : Linear Q) (ht : T ∈ tri Q) (bt : b ∈ T) (ct : c ∈ T)
    (sizes : (adj Q b).card + (adj Q c).card = 12) : 2 ≤ (adj Q b ∩ adj Q c).card := by
  have sub : adj Q b ∪ adj Q c ⊆ (univ : Line) \ T := by
    intro x h
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_union.mp h).elim
      (fun p => excluded lin p ht bt) (fun p => excluded lin p ht ct)⟩
  have le := card_le_card sub
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,(mem_filter.mp ht).2] at le
  have := card_union_add_card_inter (adj Q b) (adj Q c)
  omega

theorem sixFlat {t : Point → Nat} (six : C.card = 6) (total : ∑ x ∈ C, t x ≤ 12)
    (high : ∀ x ∈ C, 2 ≤ t x) : ∀ x ∈ C, t x ≤ 2 := by
  intro x hx
  by_contra! h
  have p := sum_lt_sum high ⟨x,hx,h⟩
  simp [six] at p
  omega
end EFL13M33Three.TriFive
