module
public import EFL13.M33Three.OutsideIncidence
public import Mathlib.Data.Fintype.Prod
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry Finset

/-- At most nine triples use two points of the union of two intersecting quads. -/
theorem inside_pair_bound {Q : Family} (lin : Linear Q) {A B : Line} (ha : A ∈ Q) (hb : B ∈ Q)
    (a : A.card = 4) (b : B.card = 4) (meet : (A ∩ B).card = 1) :
    ((tri Q).filter (fun T => 2 ≤ ((A ∪ B) ∩ T).card)).card ≤ 9 := by
  classical
  let U := A ∪ B
  let D := (tri Q).filter (fun T => 2 ≤ (U ∩ T).card)
  have one {T H : Line} (ht : T ∈ tri Q) (hh : H ∈ Q) (four : H.card = 4) :
      (H ∩ T).card ≤ 1 := by
    obtain ⟨tQ,three⟩ := mem_filter.mp ht
    exact lin H hh T tQ (by intro eq; rw [eq,three] at four; contradiction)
  have side {T H : Line} (ht : T ∈ D) (hh : H ∈ Q) (four : H.card = 4) :
      ∃ x ∈ U ∩ T, x ∉ H := by
    by_contra! h
    have sub : U ∩ T ⊆ H ∩ T := fun x hx => mem_inter.mpr ⟨h x hx,(mem_inter.mp hx).2⟩
    have le := (card_le_card sub).trans (one (mem_filter.mp ht).1 hh four)
    have ge := (mem_filter.mp ht).2
    omega
  choose x hx nx using fun T : ↥D => side T.property hb b
  choose y hy ny using fun T : ↥D => side T.property ha a
  have xSide (T : ↥D) : x T ∈ A \ B := mem_sdiff.mpr
    ⟨(mem_union.mp (mem_inter.mp (hx T)).1).resolve_right (nx T),nx T⟩
  have ySide (T : ↥D) : y T ∈ B \ A := mem_sdiff.mpr
    ⟨(mem_union.mp (mem_inter.mp (hy T)).1).resolve_left (ny T),ny T⟩
  let f (T : ↥D) : ↥(A \ B) × ↥(B \ A) := (⟨x T,xSide T⟩,⟨y T,ySide T⟩)
  have inj : Function.Injective f := by
    intro T S eq
    have ex : x T = x S := congrArg (fun z : ↥(A \ B) × ↥(B \ A) => z.1.val) eq
    have ey : y T = y S := congrArg (fun z : ↥(A \ B) × ↥(B \ A) => z.2.val) eq
    apply Subtype.ext
    by_contra ne
    have asQ (V : ↥D) : V.val ∈ Q := (mem_filter.mp (mem_filter.mp V.property).1).1
    have dis := EFL13M33Three.punctured_disjoint lin (x T) (asQ T) (asQ S)
      (mem_inter.mp (hx T)).2 (ex ▸ (mem_inter.mp (hx S)).2) ne
    have diff : y T ≠ x T := fun h => ny T (h ▸ (mem_sdiff.mp (xSide T)).1)
    exact (disjoint_left.mp dis) (mem_erase.mpr ⟨diff,(mem_inter.mp (hy T)).2⟩)
      (mem_erase.mpr ⟨diff,ey ▸ (mem_inter.mp (hy S)).2⟩)
  have raw := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_prod,Fintype.card_coe] at raw
  have ca := card_sdiff_add_card_inter A B
  have cb := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at cb
  have ac : (A \ B).card = 3 := by omega
  have bc : (B \ A).card = 3 := by omega
  rw [ac,bc] at raw
  exact raw

/-- The exterior degree bound applies to each threshold on the original family. -/
theorem exterior_above {Q : Family} (lin : Linear Q) {A B : Line} (ha : A ∈ Q) (hb : B ∈ Q)
    (a : A.card = 4) (b : B.card = 4) (meet : (A ∩ B).card = 1)
    (d : Nat) (many : 6 * d + 9 < 2 * count Q 3) : ∃ p ∉ A ∪ B, d < degree Q p := by
  classical
  let U := A ∪ B
  let O := Uᶜ
  let D := (tri Q).filter (fun T => 2 ≤ (U ∩ T).card)
  have one {T H : Line} (ht : T ∈ tri Q) (hh : H ∈ Q) (four : H.card = 4) :
      (H ∩ T).card ≤ 1 := by
    obtain ⟨tQ,three⟩ := mem_filter.mp ht
    exact lin H hh T tQ (by intro eq; rw [eq,three] at four; contradiction)
  have small {T : Line} (ht : T ∈ tri Q) : (U ∩ T).card ≤ 2 := by
    have eq : U ∩ T = (A ∩ T) ∪ (B ∩ T) := by ext x; simp [U,or_and_right]
    rw [eq]
    exact (card_union_le _ _).trans (Nat.add_le_add (one ht ha a) (one ht hb b))
  have raw : D.card ≤ 9 := inside_pair_bound lin ha hb a b meet
  have split {T : Line} (ht : T ∈ tri Q) : (O ∩ T).card + (U ∩ T).card = 3 := by
    have eq : O ∩ T = T \ U := by ext x; simp [O,and_comm]
    rw [eq,inter_comm U T,card_sdiff_add_card_inter,(mem_filter.mp ht).2]
  have sub : D ⊆ tri Q := filter_subset _ _
  have ext1 (T) (ht : T ∈ D) : 1 ≤ (O ∩ T).card := by
    have := small (sub ht)
    have := split (sub ht)
    omega
  have ext2 (T) (ht : T ∈ tri Q \ D) : 2 ≤ (O ∩ T).card := by
    obtain ⟨ht,hd⟩ := mem_sdiff.mp ht
    have lt : ¬ 2 ≤ (U ∩ T).card := fun h => hd (mem_filter.mpr ⟨ht,h⟩)
    have := split ht
    omega
  have oneSum := sum_le_sum ext1
  have twoSum := sum_le_sum ext2
  have s := sum_sdiff sub (f := fun T => (O ∩ T).card)
  have cards := card_sdiff_add_card_eq_card sub
  simp only [sum_const,smul_eq_mul,mul_one] at oneSum twoSum
  have union := card_union_add_card_inter A B
  have outside : O.card = 6 := by
    rw [Finset.card_compl]
    change 13 - (A ∪ B).card = 6
    omega
  by_contra! h
  have upper := sum_le_sum (s := O) (f := degree Q) (g := fun _ => d)
    (fun p hp => h p (mem_compl.mp hp))
  rw [incidence,sum_const,smul_eq_mul,outside] at upper
  change 6 * d + 9 < 2 * (tri Q).card at many
  omega

theorem exterior_five {Q : Family} (lin : Linear Q) {A B : Line} (ha : A ∈ Q) (hb : B ∈ Q)
    (a : A.card = 4) (b : B.card = 4) (meet : (A ∩ B).card = 1) (many : 17 ≤ count Q 3) :
    ∃ p ∉ A ∪ B, 5 ≤ degree Q p := exterior_above lin ha hb a b meet 4 (by omega)

end EFL13M33Three.Outside
