module
public import EFL13.M33Three.ShortZero
public import EFL13.M33Three.ShortWalkFinal
@[expose] public section
namespace EFL13M33Three.Outside.ShortPure
open EFL13Geometry EFL13Completion Regular Finset
variable {Q : Family}

def number (Q : Family) (d : Nat) := (univ.filter fun p => degree Q p = d).card
def shapes : List (Nat × Nat × Nat) := [(1,4,8),(2,2,9),(3,0,10)]
def Leaves (Q : Family) :=
  count Q 3 = 11 ∧ Six (tri Q) ∧ (∀ p, 1 ≤ degree Q p) ∧
  (number Q 1,number Q 2,number Q 3) ∈ shapes

theorem leafCount (t : count Q 3 = 11) (top : ∀ p, degree Q p ≤ 3)
    (low : ∀ p, 1 ≤ degree Q p) (one : ∃ p, degree Q p ≤ 1) :
    (number Q 1,number Q 2,number Q 3) ∈ shapes := by
  have mass : ∑ p : Fin 13, degree Q p = 33 := by
    rw [incidence]
    simp only [univ_inter]
    have three (U : Line) (ht : U ∈ tri Q) : U.card = 3 := (mem_filter.mp ht).2
    change (tri Q).card = 11 at t
    rw [sum_congr rfl three,sum_const,smul_eq_mul,t]
  let a := fun i p => if degree Q p = i then 1 else 0
  have size (i) : ∑ p, a i p = number Q i := by simp [a,number]
  have totals (p) : a 1 p + a 2 p + a 3 p = 1 ∧ a 1 p + 2 * a 2 p + 3 * a 3 p = degree Q p := by
    have := top p
    have := low p
    unfold a
    split_ifs <;> omega
  have n := sum_congr (s₁:=univ) rfl (fun p _ => (totals p).1)
  have m := sum_congr (s₁:=univ) rfl (fun p _ => (totals p).2)
  rw [sum_add_distrib,sum_add_distrib,size,size,size,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at n
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,size,size,size,mass] at m
  obtain ⟨p,hp⟩ := one
  have pos : 0 < number Q 1 := card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,le_antisymm hp (low p)⟩⟩
  simp only [shapes,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false]
  omega

theorem leafCut (lin : Linear Q) (lo : 11 ≤ count Q 3)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (top : ∀ p, degree Q p ≤ 3) (no : ¬ Colorable Q) : Leaves Q := by
  have t : count Q 3 = 11 := le_antisymm (by
    by_contra! h
    exact no (Walk.twelve_through_thirteen lin sz cap top h)) lo
  obtain ⟨six,one⟩ := (Walk.six_or_colour lin sz cap top lo (by omega)).resolve_left no
  have low (p) : 1 ≤ degree Q p := by
    by_contra! h
    exact no (Walk.outsidePoint lin sz cap top lo (x:=p) (by omega))
  exact ⟨t,six,low,leafCount t top low one⟩

def Refined (Q : Family) := Remaining Q ∧ ((∀ p, degree Q p ≤ 3) → Leaves Q)

theorem refineShort (lin : Linear Q) (lo : 11 ≤ count Q 3) (hi : count Q 3 ≤ 12)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (no : ¬ Colorable Q) : Refined Q :=
  ⟨finalCut lin lo hi sz cap no,fun top => leafCut lin lo sz cap top no⟩

theorem reduceShort (lin : Linear Q) (lo : 11 ≤ count Q 3) (hi : count Q 3 ≤ 12)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (rest : Refined Q → Colorable Q) : Colorable Q := by
  by_contra no
  exact no (rest (refineShort lin lo hi sz cap no))
end EFL13M33Three.Outside.ShortPure
