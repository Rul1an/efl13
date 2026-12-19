module
public import EFL13.M33Three.LeafDuoCover
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Duo
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {x y z a b e p : P} {J U V : Line}

theorem joinedSix (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (xy : x ≠ y) (dx : degree Q x = 1) (dy : degree Q y = 1)
    (size : J.card = 4) (two : ∀ p ∈ J, degree Q p = 2)
    (rest : ∀ p ∉ insert x (insert y J), 3 ≤ degree Q p)
    (ht : U ∈ tri Q) (hx : x ∈ U) (hy : y ∈ U)
    (six : Six (tri Q)) : Colorable Q := by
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
  have deg (p) : degree (completion Q) p = degree Q p := by unfold degree; rw [same]
  apply of_completion
  refine covered (linear_completion lin) (covers_completion Q) high xy ((deg _).trans dx)
    ((deg _).trans dy) size (fun p hp => (deg p).trans (two p hp)) (length_completion sz)
    (fun p hp => (rest p hp).trans (deg p).ge) ?_ (by rw [same]; exact six)
  intro m
  have v := (mem_filter.mp ht).1
  have eq := Five.same (linear_completion lin) (mem_filter.mp m).1
    (subset_completion Q v) xy (by simp) (by simp) hx hy
  have := (mem_filter.mp ht).2
  rw [← eq] at this
  simp [xy] at this

theorem lossTwo (xy : x ≠ y) (dx : degree Q x = 1) (dy : degree Q y = 1)
    (low : ∀ p, p ≠ x → p ≠ y → 2 ≤ degree Q p) : Sharp.loss Q = 2 := by
  have hy : y ∈ (univ : Line).erase x := mem_erase.mpr ⟨xy.symm,mem_univ _⟩
  unfold Sharp.loss
  rw [← sum_erase_add _ _ (mem_univ x),← sum_erase_add _ _ hy]
  have z : ∑ p ∈ (univ.erase x).erase y, (2 - degree Q p) = 0 := by
    apply sum_eq_zero
    intro p hp
    simp only [mem_erase] at hp
    exact Nat.sub_eq_zero_of_le (low p hp.2.1 hp.1)
  rw [z,dx,dy]

theorem joined (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (xy : x ≠ y) (dx : degree Q x = 1) (dy : degree Q y = 1)
    (size : J.card = 4) (two : ∀ p ∈ J, degree Q p = 2)
    (rest : ∀ p ∉ insert x (insert y J), 3 ≤ degree Q p)
    (ht : U ∈ tri Q) (hx : x ∈ U) (hy : y ∈ U)
    (t : count Q 3 = 11) (top : ∀ p, degree Q p ≤ 4) (sep : Sharp.apart Q) :
    Colorable Q := by
  have low (p) (nx : p ≠ x) (ny : p ≠ y) : 2 ≤ degree Q p := by
    by_cases h : p ∈ J
    · exact (two p h).ge
    have := rest p (by simp [nx,ny,h])
    omega
  rcases Pad.sixOrDone lin sz cap t top sep (lossTwo xy dx dy low).le with six|ok
  · exact joinedSix lin sz cap xy dx dy size two rest ht hx hy six
  exact ok

end Duo
end EFL13M33Three.Outside.Regular.Leaf
