module
public import EFL13.M33Three.ShortTwinPaint
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk
open EFL13Geometry EFL13Completion EFLFan Finset
variable {Q : Family} {c : Line → C} {x y : P}

theorem twinCount (top : ∀ p, degree Q p ≤ 3) (lo : 11 ≤ count Q 3)
    (xy : x ≠ y) (dx : degree Q x = 0) (dy : degree Q y = 0) :
    count Q 3 = 11 ∧ ∀ p, p ≠ x → p ≠ y → 3 ≤ degree Q p := by
  let A := (univ.erase x).erase y
  have n : A.card = 11 := by
    rw [show A = (univ.erase x).erase y from rfl,card_erase_of_mem
      (mem_erase.mpr ⟨xy.symm,mem_univ _⟩),card_erase_of_mem (mem_univ x),
      card_univ,Fintype.card_fin]
  have total : ∑ p ∈ A, degree Q p = count Q 3 * 3 := by
    have mass : ∑ p : Fin 13, degree Q p = count Q 3 * 3 := by
      rw [incidence]
      simp only [univ_inter]
      have three (U : Line) (ht : U ∈ tri Q) : U.card = 3 := (mem_filter.mp ht).2
      rw [sum_congr rfl three,sum_const,smul_eq_mul]
      rfl
    rw [← add_sum_erase _ _ (mem_univ x),← add_sum_erase _ _
      (show y ∈ univ.erase x from mem_erase.mpr ⟨xy.symm,mem_univ _⟩),dx,dy,zero_add,zero_add] at mass
    exact mass
  have le := sum_le_sum (s:=A) (fun p _ => top p)
  rw [sum_const,smul_eq_mul,n] at le
  refine ⟨by omega,?_⟩
  intro p px py
  have m : p ∈ A := mem_erase.mpr ⟨py,mem_erase.mpr ⟨px,mem_univ _⟩⟩
  have bound := sum_le_sum (s:=A.erase p) (fun z _ => top z)
  rw [sum_const,smul_eq_mul,card_erase_of_mem m,n] at bound
  rw [← add_sum_erase _ _ m] at total
  omega

theorem twins (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (top : ∀ p, degree Q p ≤ 3) (lo : 11 ≤ count Q 3)
    (xy : x ≠ y) (dx : degree Q x = 0) (dy : degree Q y = 0) : Colorable Q := by
  obtain ⟨t,rest⟩ := twinCount top lo xy dx dy
  rcases six_or_colour lin sz cap top lo (by omega) with done|⟨six,_⟩
  · exact done
  obtain ⟨c,ok,small⟩ := balance (by omega : count Q 3 ≤ 12) six
  obtain ⟨f,inj,a⟩ := twinHall ok t.le top rest small (fun _ => y)
  obtain ⟨g,inj',b⟩ := twinHall ok t.le top (x:=y) (y:=x) (fun p py px => rest p px py) small f
  obtain ⟨h,valid⟩ := twinPaint ok xy dx dy a b
  let M := moved Q x f ∪ moved Q y g
  let R := pairs Q \ M
  have pair : Pairs R := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2
  have bound (p) (px : p ≠ x) (py : p ≠ y) : d R p ≤ 6 := by
    have L := card_le_card (show atPt R p ⊆ atPt (pairs Q) p from filter_subset_filter _ sdiff_subset)
    have := rest p px py
    have := pairs_bound lin p (by omega)
    unfold d
    omega
  have lim (p) : d R p ≤ 7 := by
    by_cases px : p = x
    · subst p
      refine le_trans (card_le_card (filter_subset_filter _ ?_)) (left Q x inj)
      exact sdiff_subset_sdiff (Subset.refl _) subset_union_left
    by_cases py : p = y
    · subst p
      refine le_trans (card_le_card (filter_subset_filter _ ?_)) (left Q y inj')
      exact sdiff_subset_sdiff (Subset.refl _) subset_union_right
    exact (bound _ px py).trans (by decide)
  obtain ⟨v,hv,_⟩ := last pair lim (thin_two pair bound) h valid
  have sub : Q ⊆ (tri Q ∪ M) ∪ R := by
    intro T ht
    by_cases two : T.card = 2
    · by_cases m : T ∈ M
      · exact mem_union_left _ (mem_union_right _ m)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ht,two⟩,m⟩)
    have := sz T ht
    have := cap T ht
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht,by omega⟩))
  refine ⟨fun T => v T.val,?_⟩
  rintro A B ne ⟨p,hp,hq⟩ e
  exact ne (Subtype.ext (hv p (mem_filter.mpr ⟨sub A.property,hp⟩)
    (mem_filter.mpr ⟨sub B.property,hq⟩) e))
end EFL13M33Three.Outside.Regular.Walk
