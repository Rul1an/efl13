module
public import EFL13.M36.Plan
@[expose] public section

namespace EFLM36Star
open Finset EFL13Geometry EFL13M32Pairs EFLThreeFivesM25 LL EFLM34Overlap TutteLean EFL13TriplePalette

def occupies (A : Family) (x y : Fin 13) : Bool := decide ((thru A x).Nonempty ∧ (thru A y).Nonempty)
def reservedGain (A B : Family) (tags : List Edge) (x y : Fin 13) :=
  gainAt tags x y + (occupies A x y).toNat + (occupies B x y).toNat

private theorem three_colors (D : Finset Nat) (a b t : Bool) (ha : a = true → 11 ∈ D)
    (hb : b = true → 12 ∈ D) (ht : t = true → ∃ k ∈ D, k < 11) :
    t.toNat + a.toNat + b.toNat ≤ D.card := by
  let R := (D.erase 11).erase 12
  have one : a.toNat + (D.erase 11).card ≤ D.card := by
    cases a with
    | false => simpa using card_le_card (erase_subset 11 D)
    | true => have c := card_erase_add_one (ha rfl); simpa [Nat.add_comm] using c.le
  have two : b.toNat + R.card ≤ (D.erase 11).card := by
    cases b with
    | false => simpa [R] using card_le_card (erase_subset 12 (D.erase 11))
    | true =>
      have m : 12 ∈ D.erase 11 := mem_erase.mpr ⟨by decide,hb rfl⟩
      have c := card_erase_add_one m
      simpa [R,Nat.add_comm] using c.le
  have small : t.toNat ≤ R.card := by
    cases t with
    | false => exact Nat.zero_le _
    | true =>
      obtain ⟨k,m,lt⟩ := ht rfl
      exact card_pos.mpr ⟨k,mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,m⟩⟩⟩
  omega

private theorem fixed_common {F A : Family} (sub : A ⊆ F) {d : EFL13Geometry.Line → Nat}
    (k : Nat) (fixed : ∀ L ∈ A, d L = k) {x y : Fin 13} (h : occupies A x y = true) :
    k ∈ atColors F d x ∩ atColors F d y := by
  obtain ⟨⟨L,l⟩,⟨M,m⟩⟩ := of_decide_eq_true h
  have one {z} {N} (n : N ∈ thru A z) : k ∈ atColors F d z := by
    obtain ⟨n,zn⟩ := mem_thru.mp n
    exact mem_image.mpr ⟨N,mem_thru.mpr ⟨sub n,zn⟩,fixed _ n⟩
  exact mem_inter.mpr ⟨one l,one m⟩

theorem reserve_start {T A B : Family} {c : EFL13Geometry.Line → Nat} (valid : Valid T c)
    (short : ∀ L ∈ T, c L < 11) (pa : ∀ L ∈ A, ∀ M ∈ A, L ≠ M → Disjoint L M)
    (pb : ∀ L ∈ B, ∀ M ∈ B, L ≠ M → Disjoint L M)
    (ta : Disjoint T A) (tb : Disjoint T B) (ab : Disjoint A B)
    (fib : PairFib T c) (tags : List Edge) (marked : ∀ e ∈ tags, Shared T c e.1 e.2) :
    ∃ d, Valid (T ∪ (A ∪ B)) d ∧ PairFib T d ∧ sharedLower (T ∪ (A ∪ B)) d (reservedGain A B tags) := by
  classical
  let d (L : EFL13Geometry.Line) := if L ∈ A then 11 else if L ∈ B then 12 else c L
  have ca (L) (l : L ∈ A) : d L = 11 := by simp [d,l]
  have cb (L) (l : L ∈ B) : d L = 12 := by
    have n : L ∉ A := fun m => disjoint_left.mp ab m l
    simp [d,n,l]
  have ct (L) (l : L ∈ T) : d L = c L := by
    have a : L ∉ A := disjoint_left.mp ta l
    have b : L ∉ B := disjoint_left.mp tb l
    simp [d,a,b]
  refine ⟨d,⟨?_,?_⟩,?_,?_⟩
  · intro L l
    rcases mem_union.mp l with t | v
    · rw [ct L t]; exact valid.1 L t
    · rcases mem_union.mp v with a | b
      · rw [ca L a]; decide
      · rw [cb L b]; decide
  · intro L l M m ne hit
    simp only [mem_union] at l m
    rcases l with l | l | l <;> rcases m with m | m | m
    · rw [ct L l,ct M m]; exact valid.2 L l M m ne hit
    · rw [ct L l,ca M m]; have := short L l; omega
    · rw [ct L l,cb M m]; have := short L l; omega
    · rw [ca L l,ct M m]; have := short M m; omega
    · exact False.elim (hit.ne_empty (disjoint_iff_inter_eq_empty.mp (pa L l M m ne)))
    · rw [ca L l,cb M m]; decide
    · rw [cb L l,ct M m]; have := short M m; omega
    · rw [cb L l,ca M m]; decide
    · exact False.elim (hit.ne_empty (disjoint_iff_inter_eq_empty.mp (pb L l M m ne)))
  · intro L l M m N n eq eq'
    rw [ct L l,ct M m] at eq
    rw [ct L l,ct N n] at eq'
    exact fib L l M m N n eq eq'
  · intro x y
    apply three_colors
    · exact fixed_common (fun L l => mem_union_right _ (mem_union_left _ l)) _ ca
    · exact fixed_common (fun L l => mem_union_right _ (mem_union_right _ l)) _ cb
    · intro h
      have bound := gain_shared marked x y
      change (tags.any _).toNat ≤ _ at bound
      change tags.any _ = true at h
      rw [h] at bound
      obtain ⟨k,m⟩ := card_pos.mp (show 0 < _ from bound)
      have occ {z} (m : k ∈ atColors T c z) : k ∈ atColors (T ∪ (A ∪ B)) d z ∧ k < 11 := by
        obtain ⟨L,l,rfl⟩ := mem_image.mp m
        obtain ⟨t,zl⟩ := mem_thru.mp l
        exact ⟨mem_image.mpr ⟨L,mem_thru.mpr ⟨mem_union_left _ t,zl⟩,ct _ t⟩,short _ t⟩
      obtain ⟨p,q⟩ := mem_inter.mp m
      exact ⟨k,mem_inter.mpr ⟨(occ p).1,(occ q).1⟩,(occ p).2⟩

end EFLM36Star
