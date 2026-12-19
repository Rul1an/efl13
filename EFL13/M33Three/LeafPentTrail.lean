module
public import EFL13.M33Three.LeafPentRepair
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
variable {x y z p : P} {U V W T D F : Line} {B S : Family} {f : Line → Line}
namespace Round
variable {a b : P → P} {O : Line} {t i j : ℕ} {u : ℕ → P}

structure Board (O : Line) (a b : P → P) : Prop where
  aInv : Function.Involutive a
  bInv : Function.Involutive b
  ac : ∀ p ∈ O, a p ∈ O
  bc : ∀ p ∈ O, b p ∈ O
  apart : ∀ p ∈ O, a p = b p → a p = p

structure Trail (O : Line) (a b : P → P) (t : ℕ) (u : ℕ → P) : Prop where
  inside : ∀ i, i ≤ t → u i ∈ O
  uniq : ∀ i j, i ≤ t → j ≤ t → u i = u j → i = j
  aa : ∀ k, 2*k+1 ≤ t → a (u (2*k)) = u (2*k+1)
  bb : ∀ k, 2*k+2 ≤ t → b (u (2*k+1)) = u (2*k+2)

def track (u : ℕ → P) (t : ℕ) : Line := (range (t+1)).image u

theorem memTrack {p : P} : p ∈ track u t ↔ ∃ i ≤ t, u i = p := by
  simp [track]

theorem Trail.size (h : Trail O a b t u) : (track u t).card = t+1 := by
  unfold track
  rw [card_image_of_injOn,card_range]
  intro i hi j hj
  exact h.uniq i j (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj))

theorem Trail.sub (h : Trail O a b t u) : track u t ⊆ O := by
  intro p hp
  obtain ⟨i,m,rfl⟩ := memTrack.mp hp
  exact h.inside i m

theorem Trail.left (h : Trail O a b t u) (g : Board O a b)
    (hi : i ≤ t) (int : i < t ∨ t % 2 = 1) :
    ∃ j ≤ t, j ≠ i ∧ a (u i) = u j := by
  let k := i/2
  rcases (show i = 2*k ∨ i = 2*k+1 by unfold k; omega) with e|e
  · exact ⟨2*k+1,by omega,by omega,by rw [e]; exact h.aa k (by omega)⟩
  refine ⟨2*k,by omega,by omega,?_⟩
  exact (congrArg (fun x => a (u x)) e).trans ((congrArg a (h.aa k (by omega)).symm).trans (g.aInv _))

theorem Trail.right (h : Trail O a b t u) (g : Board O a b)
    (hi : i ≤ t) (pos : 0 < i) (int : i < t ∨ t % 2 = 0) :
    ∃ j ≤ t, 0 < j ∧ j ≠ i ∧ b (u i) = u j := by
  let k := (i-1)/2
  rcases (show i = 2*k+1 ∨ i = 2*k+2 by unfold k; omega) with e|e
  · exact ⟨2*k+2,by omega,by omega,by omega,by rw [e]; exact h.bb k (by omega)⟩
  refine ⟨2*k+1,by omega,by omega,by omega,?_⟩
  exact (congrArg (fun x => b (u x)) e).trans ((congrArg b (h.bb k (by omega)).symm).trans (g.bInv _))

theorem Trail.endB (h : Trail O a b t u) (g : Board O a b) (hit : b (u 0) ∈ track u t) :
    b (u 0) = u 0 ∨ t % 2 = 1 ∧ b (u 0) = u t := by
  obtain ⟨i,m,e⟩ := memTrack.mp hit
  by_cases z : i = 0
  · exact .inl (e.symm.trans (congrArg u z))
  by_cases k : i = t ∧ t % 2 = 1
  · exact .inr ⟨k.2,e.symm.trans (congrArg u k.1)⟩
  obtain ⟨j,hj,hp,_,a'⟩ := h.right g m (by omega) (by omega)
  have := h.uniq j 0 hj (Nat.zero_le _) (a'.symm.trans ((congrArg b e).trans (g.bInv _)))
  omega

end Round
end Pent
end EFL13M33Three.Outside.Regular.Leaf
