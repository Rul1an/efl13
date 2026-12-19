module
public import EFL13.M33Three.LeafPentSix
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pad
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {p q : P} {D : Finset C} {J : Finset (C ⊕ C)}

theorem fiveSlots (s : Plan Q D) (zero : degree Q p = 0) (top : ∀ x, degree Q x ≤ 5)
    (eleven : 11 ≤ (weak Q).card + (high Q).card)
    (hi : ∀ i, (zoneOf Q c i).card ≤ 9) (few : (busy Q c).card ≤ 2) :
    ∃ f : C ⊕ C → P, Function.Injective f ∧ ∀ j, f j ∈ slot Q p c D j := by
  apply (all_card_le_biUnion_card_iff_existsInjective' (slot Q p c D)).mp
  intro J
  let A := J.biUnion (slot Q p c D)
  have size := card_toLeft_add_card_toRight (u:=J)
  have left : J.toLeft.card ≤ 6 := card_le_univ _
  have right : J.toRight.card ≤ 6 := card_le_univ _
  change J.card ≤ A.card
  by_cases large : 6 ≤ J.toLeft.card
  · have sub : univ.erase p ⊆ A := by
      intro x hx
      have := top x
      exact demand x (mem_erase.mp hx).1 (by omega)
    have le := card_le_card sub
    rw [card_erase_of_mem (mem_univ p),card_univ,Fintype.card_fin] at le
    omega
  have two := s.two
  have small := s.few
  have three := s.three
  have total := s.total
  obtain ⟨single,triple⟩ := reach hi few p D J
  change 1 ≤ J.toLeft.card → 3 ≤ A.card at single
  change 3 ≤ J.toLeft.card → 6 ≤ A.card at triple
  by_cases w : weak Q ⊆ A
  · by_cases h : high Q ⊆ A
    · have dis : Disjoint (weak Q) (high Q) := by
        apply disjoint_left.mpr
        intro x hx hy
        have := (mem_filter.mp hx).2
        have := (mem_filter.mp hy).2
        omega
      have n := card_le_card (union_subset w h)
      rw [card_union_of_disjoint dis] at n
      omega
    have j : J.toRight ⊆ D := by
      intro i m
      by_contra n
      apply h
      intro x hx
      exact mem_biUnion.mpr ⟨.inr i,mem_toRight.mp m,by simpa [slot,n] using hx⟩
    have l : J.toLeft.card ≤ 3 := by
      by_contra! more
      apply h
      intro x hx
      have d := (mem_filter.mp hx).2
      exact demand x (by grind) (by omega)
    have := card_le_card j
    have := card_le_card w
    omega
  have j : J.toRight ⊆ Dᶜ := by
    intro i m
    apply mem_compl.mpr
    intro n
    apply w
    intro x hx
    exact mem_biUnion.mpr ⟨.inr i,mem_toRight.mp m,by simpa [slot,n] using hx⟩
  have l : J.toLeft.card ≤ 2 := by
    by_contra! more
    apply w
    intro x hx
    have d := (mem_filter.mp hx).2
    exact demand x (by grind) (by omega)
  by_cases non : J.toRight.Nonempty
  · obtain ⟨i,m⟩ := non
    have n := mem_compl.mp (j m)
    have h : high Q ⊆ A := fun _ hx =>
      mem_biUnion.mpr ⟨.inr i,mem_toRight.mp m,by simpa [slot,n] using hx⟩
    have := card_le_card j
    have := card_le_card h
    omega
  have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp non)
  omega

theorem coveredFive (lin : Linear Q) (cov : Covers Q)
    (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (zero : degree Q p = 0) (low : ∀ x, x ≠ p → 2 ≤ degree Q x)
    (top : ∀ x, degree Q x ≤ 5) (m : Plan Q D)
    (eleven : 11 ≤ (weak Q).card + (high Q).card) (t : count Q 3 = 11)
    (six : Six (tri Q)) : Colorable Q := by
  obtain ⟨b,hb,short,few⟩ := even t.le six
  obtain ⟨f,inj,good⟩ := fiveSlots m zero top eleven short few
  let g := fun i : C => f (.inl i)
  let L := univ.image g
  have s : Choice Q p L := extract m zero inj good
  have edges := edges lin cov cap zero s
  have same : moved Q p g = spokes p L := by
    ext T
    constructor
    · intro h
      obtain ⟨i,e⟩ := (mem_filter.mp h).2
      exact mem_image.mpr ⟨g i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,e.symm⟩
    intro h
    refine mem_filter.mpr ⟨edges h,?_⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨i,rfl⟩
  have free (i) : g i ∈ avail Q b p i := by
    refine mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,?_,(mem_filter.mp (good (.inl i))).2⟩)
    intro hit
    obtain ⟨T,ht,_⟩ := mem_image.mp hit
    have : 0 < degree Q p := card_pos.mpr ⟨T,ht⟩
    omega
  obtain ⟨v,valid⟩ := gifts hb g free
  rw [same] at valid
  let R := pairs Q \ spokes p L
  let H := tri Q ∪ spokes p L
  have pair : Pairs R := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2
  have dis : Disjoint H R := by
    apply disjoint_left.mpr
    intro T ht hr
    have old := (mem_union.mp ht).resolve_right (mem_sdiff.mp hr).2
    have := (mem_filter.mp old).2
    have := pair T hr
    omega
  have tr := s.move edges
  obtain ⟨b,hb,_⟩ := walk pair dis (tr.room lin low) (s.framed tr lin cov cap low)
    (s.many zero tr) v valid
  have sub : Q ⊆ H ∪ R := by
    intro T ht
    by_cases has : T ∈ spokes p L
    · exact mem_union_left _ (mem_union_right _ has)
    have := sz T ht
    have := cap T ht
    by_cases three : T.card = 3
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht,three⟩))
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ht,by omega⟩,has⟩)
  refine ⟨fun T => b T.val,?_⟩
  rintro A B ne ⟨x,hx,hy⟩ e
  exact ne (Subtype.ext (hb x (mem_filter.mpr ⟨sub A.property,hx⟩)
    (mem_filter.mpr ⟨sub B.property,hy⟩) e))


theorem zeroFive (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (zero : degree Q p = 0) (low : ∀ x, x ≠ p → 2 ≤ degree Q x)
    (top : ∀ x, degree Q x ≤ 5) (t : count Q 3 = 11)
    (w : (weak Q).card = 5) (h : (high Q).card = 6) (six : Six (tri Q)) : Colorable Q := by
  have same : tri (completion Q) = tri Q := by
    ext L
    constructor
    · intro h
      obtain ⟨m,l⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨(mem_union.mp m).resolve_right ?_,l⟩
      intro bad
      have := (mem_missing.mp bad).1
      omega
    intro h
    exact mem_filter.mpr ⟨subset_completion Q (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have high (L) (l : L ∈ completion Q) : L.card ≤ 3 := by
    rcases mem_union.mp l with h|h
    · exact cap _ h
    rw [(mem_missing.mp h).1]
    decide
  have deg (x) : degree (completion Q) x = degree Q x := by unfold degree; rw [same]
  apply of_completion
  have weakEq : weak (completion Q) = weak Q := by unfold weak; simp only [deg]
  have highEq : Walk.high (completion Q) = Walk.high Q := by unfold Walk.high; simp only [deg]
  let D : Finset C := {0,1,2}
  have ok : Plan (completion Q) D := by
    constructor <;> first | decide | simp only [weakEq,highEq,w,h]; decide
  exact coveredFive (linear_completion lin) (covers_completion Q) (length_completion sz) high
    ((deg p).trans zero) (fun x n => (low x n).trans (deg x).ge)
    (fun x => (deg x).le.trans (top x)) ok (by rw [weakEq,highEq,w,h])
    (by change (tri (completion Q)).card = 11; rw [same]; exact t) (by rwa [same])

end Pad
end EFL13M33Three.Outside.Regular.Leaf
