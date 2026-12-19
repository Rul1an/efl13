module
public import EFL13.M33Three.ShortWalkBoost
public import EFL13.M33Three.ShortPureNext
@[expose] public section
namespace EFL13M33Three.Outside.ShortPure
open EFL13Geometry EFL13Completion EFLFan Regular Finset

def AfterWalk (Q : Family) :=
  OpenCase Q ∧
  ((∀ p, 2 ≤ degree Q p) →
    (∃ p, 4 ≤ degree Q p) ∧ (3 ≤ (Walk.high Q).card → ¬ Six (tri Q)))

theorem cutWalk {Q : Family} (lin : Linear Q) (lo : 11 ≤ count Q 3) (hi : count Q 3 ≤ 12)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3) (no : ¬ Colorable Q) :
    AfterWalk Q := by
  refine ⟨restrict lin lo hi sz cap no,fun low => ⟨?_,fun many six =>
    no (Walk.three_suffices lin sz cap low hi many six)⟩⟩
  by_contra! h
  exact no (Walk.between_two_and_three lin sz cap low (fun p => by have := h p; omega) (by omega))

def Required (Q : Family) := (∀ L ∈ Q, L.card ≤ 3) →
  11 ≤ count Q 3 → count Q 3 ≤ 12 → AfterWalk Q
end EFL13M33Three.Outside.ShortPure
