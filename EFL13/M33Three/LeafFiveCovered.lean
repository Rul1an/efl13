module
public import EFL13.M33Three.LeafFiveFunds
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Five
variable {p : P} {J : Line}

theorem fiveCovered (lin : Linear Q) (cov : Covers Q) (sz : ∀ U ∈ Q, 2 ≤ U.card)
    (cap : ∀ U ∈ Q, U.card ≤ 3) (ext : p ∉ J) (size : J.card = 4) (one : degree Q p = 1)
    (two : ∀ x ∈ J, degree Q x = 2) (rest : ∀ x ∉ insert p J, 3 ≤ degree Q x)
    (hi : count Q 3 ≤ 11) (six : Six (tri Q)) : Colorable Q := by
  let L := insert p J
  have large : L.card = 5 := by unfold L; rw [card_insert_of_notMem ext,size]
  have low (x) (hx : x ∈ L) : 1 ≤ degree Q x := by
    rcases mem_insert.mp hx with rfl|a
    · exact one.ge
    rw [two x a]
    decide
  obtain ⟨a,T,ok,many,small⟩ := light hi six
  obtain ⟨B,s⟩ := internal lin cov cap ext size one (fun x hx => (two x hx).le) a
  let R := leftOver Q L B
  let W := active L R
  have iso (x) (h : x ∈ W) (ne : x ≠ p) : x ∈ J ∧ Isolated Q L x := by
    obtain ⟨u,v⟩ := mem_filter.mp h
    have j := (mem_insert.mp u).resolve_left ne
    exact ⟨j,activeLow lin s u ne (two x j) v⟩
  have few : W.card ≤ 2 := by
    have lim : (W.erase p).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨m,n⟩ := mem_erase.mp hx
      obtain ⟨r,l⟩ := mem_erase.mp hy
      obtain ⟨u,v⟩ := iso x n m
      obtain ⟨u',v'⟩ := iso y l r
      exact uniqueIsolated lin cov cap ext size one u u' (two x u) (two y u') v v'
    by_cases h : p ∈ W
    · rw [card_erase_of_mem h] at lim
      omega
    rw [erase_eq_of_notMem h] at lim
    omega
  have cross (x) (h : x ∈ W) : neighbours R x ⊆ Lᶜ := by
    by_cases e : x = p
    · subst x
      exact activeLeaf lin s (mem_insert_self _ _) one large (mem_filter.mp h).2
    exact fun y m => mem_compl.mpr (fun k => (iso x h e).2 y k (sdiff_subset (near.mp m)))
  obtain ⟨f,valid⟩ := finishMarked lin large rest low ok many small s few cross
  have sub : Q ⊆ (tri Q ∪ marked Q L B) ∪ R := by
    intro U h
    by_cases pair : U.card = 2
    · by_cases insideU : U ∈ marked Q L B
      · exact mem_union_left _ (mem_union_right _ insideU)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨h,pair⟩,insideU⟩)
    have := sz U h
    have := cap U h
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,by omega⟩))
  refine ⟨fun U => f U.val,?_⟩
  rintro X Y ne ⟨x,hp,hq⟩ e
  exact ne (Subtype.ext (valid x (mem_filter.mpr ⟨sub X.property,hp⟩)
    (mem_filter.mpr ⟨sub Y.property,hq⟩) e))
end Five
end EFL13M33Three.Outside.Regular.Leaf
