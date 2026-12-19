module
public import EFL13.M33Three.ShortReserveStar
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk
open EFL13Geometry EFL13Completion EFLFan Finset
variable {Q : Family} {c : Line → C} {x y : P}

def ridge (R : Family) (B : Line) :=
  ∀ p q : P, d R p = 7 → d R q = 7 → ({p,q} : Line) ∈ R → p ∈ B ∧ q ∈ B

theorem broken {R : Family} {B : Line} (pair : Pairs R) (size : B.card ≤ 3)
    (bound : ∀ p, d R p ≤ 7) (h : ridge R B)
    (ax : x ∈ B) (e : ({x,y} : Line) ∈ R) :
    Thin (R.erase {x,y}) := by
  intro p q r hp hq hr pq pr
  have full (u : P) (hu : d (R.erase {x,y}) u = 7) : d R u = 7 ∧ u ≠ x := by
    have := bound u
    have j := dec e u
    split at j <;> grind
  have a := h p q (full _ hp).1 (full _ hq).1 (mem_erase.mp pq).2
  have b := h p r (full _ hp).1 (full _ hr).1 (mem_erase.mp pr).2
  have ne (v) (edge : ({p,v} : Line) ∈ R.erase {x,y}) : p ≠ v := by
    rintro rfl
    have := pair _ (mem_erase.mp edge).2
    simp at this
  by_contra qr
  have sub : ({p,q,r} : Line) ⊆ B.erase x :=
    insert_subset (mem_erase.mpr ⟨(full _ hp).2,a.1⟩)
      (insert_subset (mem_erase.mpr ⟨(full _ hq).2,a.2⟩)
        (singleton_subset_iff.mpr (mem_erase.mpr ⟨(full _ hr).2,b.2⟩)))
  have le := card_le_card sub
  rw [card_erase_of_mem ax,card_insert_of_notMem (by simp [ne _ pq,ne _ pr]),
    card_insert_of_notMem (by simp [qr]),card_singleton] at le
  omega

theorem starDegree (lin : Linear Q) (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (dx : degree Q x = 0) (low : ∀ p, p ≠ x → 2 ≤ degree Q p)
    {f : C → P} (inj : Function.Injective f) (all : weak Q ⊆ univ.image f) :
    (∀ p, d (pairs Q \ moved Q x f) p ≤ 7) ∧ ridge (pairs Q \ moved Q x f) (weak Q) := by
  let R := pairs Q \ moved Q x f
  have taken (p) (hp : p ∈ weak Q) : ({x,p} : Line) ∈ moved Q x f := by
    have ne : x ≠ p := by
      have := (mem_filter.mp hp).2
      rintro rfl
      omega
    obtain ⟨i,_,e⟩ := mem_image.mp (all hp)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨(forced_pair lin cov ne).mpr ?_,by simp [ne]⟩,
      i,by rw [e]⟩
    rintro ⟨T,ht,xt,_,ge⟩
    have : 0 < degree Q x := card_pos.mpr ⟨T,mem_filter.mpr
      ⟨mem_filter.mpr ⟨ht,le_antisymm (cap _ ht) ge⟩,xt⟩⟩
    omega
  have off (p) (px : p ≠ x) : d R p ≤ 7 ∧ (d R p = 7 → p ∈ weak Q) := by
    have dp := low p px
    have hi : d (pairs Q) p ≤ 13 - (2 * degree Q p + 1) := pairs_bound lin p (by omega)
    have sub : atPt R p ⊆ atPt (pairs Q) p := filter_subset_filter _ sdiff_subset
    by_cases two : degree Q p = 2
    · have hp : p ∈ weak Q := mem_filter.mpr ⟨mem_univ _,two⟩
      have lt : d R p < d (pairs Q) p := by
        apply card_lt_card
        refine ⟨sub,fun rev => ?_⟩
        have m := taken p hp
        have j := rev (mem_filter.mpr ⟨(mem_filter.mp m).1,by simp⟩)
        exact (mem_sdiff.mp (mem_filter.mp j).1).2 m
      exact ⟨by omega,fun _ => hp⟩
    have le : d R p ≤ d (pairs Q) p := card_le_card sub
    exact ⟨by omega,by intro h; omega⟩
  constructor
  · intro p
    by_cases px : p = x
    · subst p; exact left Q x inj
    exact (off _ px).1
  intro p q hp hq pq
  have different : p ≠ q := by
    rintro rfl
    have := (mem_filter.mp (mem_sdiff.mp pq).1).2
    simp at this
  have gone := (mem_sdiff.mp pq).2
  by_cases px : p = x
  · subst p
    exact (gone (taken q ((off q different.symm).2 hq))).elim
  have pw := (off p px).2 hp
  by_cases qx : q = x
  · subst q
    exact (gone (by rw [pair_comm]; exact taken p pw)).elim
  exact ⟨pw,(off q qx).2 hq⟩
end EFL13M33Three.Outside.Regular.Walk
