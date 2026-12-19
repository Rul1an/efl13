module
public import EFL13.M33Three.LeafPentTrail
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
variable {x y z p : P} {U V W T D F : Line} {B S : Family} {f : Line → Line}
namespace Round
variable {a b : P → P} {O : Line} {t i j : ℕ} {u : ℕ → P}

theorem Trail.stretch (h : Trail O a b t u) (g : Board O a b)
    (last : t % 2 = 0 → a (u t) = u t)
    (fixed : ∀ p ∈ O, a p = p → p = u t)
    (miss : b (u 0) ∉ track u t) :
    ∃ v, Trail O a b (t+2) v ∧ v (t+2) = u t := by
  let p := b (u 0)
  let q := a p
  have pm : p ∈ O := g.bc _ (h.inside 0 (Nat.zero_le _))
  have qm : q ∈ O := g.ac _ pm
  have free (i) (m : i ≤ t) : p ≠ u i := fun e => miss (memTrack.mpr ⟨i,m,e.symm⟩)
  have diff : q ≠ p := fun e => free t le_rfl (fixed p pm e)
  have fresh (i) (m : i ≤ t) : q ≠ u i := by
    intro e
    have pe : p = a (u i) := (g.aInv p).symm.trans (congrArg a e)
    by_cases c : i = t ∧ t % 2 = 0
    · exact free t le_rfl (pe.trans ((congrArg (fun z => a (u z)) c.1).trans (last c.2)))
    obtain ⟨j,l,_,r⟩ := h.left g m (by omega)
    exact free j l (pe.trans r)
  let v : ℕ → P := fun i => if i = 0 then q else if i = 1 then p else u (i-2)
  have zero : v 0 = q := rfl
  have one : v 1 = p := rfl
  have more (i) : v (i+2) = u i := by simp [v]
  refine ⟨v,⟨?_,?_,?_,?_⟩,more t⟩
  · rintro (_|_|i) m
    · exact qm
    · exact pm
    rw [more]; exact h.inside _ (by omega)
  · rintro (_|_|i) (_|_|j) m n e
    · rfl
    · exact (diff e).elim
    · rw [zero,more] at e; exact (fresh j (by omega) e).elim
    · exact (diff e.symm).elim
    · rfl
    · rw [one,more] at e; exact (free j (by omega) e).elim
    · rw [more,zero] at e; exact (fresh i (by omega) e.symm).elim
    · rw [more,one] at e; exact (free i (by omega) e.symm).elim
    rw [more,more] at e
    have := h.uniq i j (by omega) (by omega) e
    omega
  · rintro (_|k) m
    · exact g.aInv p
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega,show 2*(k+1) = 2*k+2 by omega,more,more]
    exact h.aa _ (by omega)
  · rintro (_|k) m
    · exact g.bInv (u 0)
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega,show 2*(k+1) = 2*k+2 by omega,more,more]
    exact h.bb _ (by omega)

theorem Trail.longest (h : Trail O a b t u) (g : Board O a b)
    (last : t % 2 = 0 → a (u t) = u t)
    (fixed : ∀ p ∈ O, a p = p → p = u t) :
    ∃ n v, Trail O a b n v ∧ n % 2 = t % 2 ∧ v n = u t ∧
        (b (v 0) = v 0 ∨ n % 2 = 1 ∧ b (v 0) = v n) := by
  classical
  let good (n : ℕ) := n % 2 = t % 2 ∧ ∃ v, Trail O a b n v ∧ v n = u t
  let G := (range O.card).filter good
  have inside {n} (ok : good n) : n ∈ G := by
    obtain ⟨v,j,_⟩ := ok.2
    have le := card_le_card j.sub
    rw [j.size] at le
    exact mem_filter.mpr ⟨mem_range.mpr le,ok⟩
  have live : G.Nonempty := ⟨t,inside ⟨rfl,u,h,rfl⟩⟩
  let n := G.max' live
  obtain ⟨par,v,s,e⟩ := (mem_filter.mp (G.max'_mem live)).2
  refine ⟨n,v,s,par,e,s.endB g ?_⟩
  by_contra miss
  obtain ⟨w,tr,eq⟩ := s.stretch g (fun z => by rw [e]; exact last (par.symm.trans z))
    (fun p m r => (fixed p m r).trans e.symm) miss
  have ne : n % 2 = t % 2 := par
  have up : n+2 ∈ G := inside ⟨by omega,w,tr,eq.trans e⟩
  exact (show ¬ n+2 ≤ n by omega) (G.le_max' _ up)

end Round
end Pent
end EFL13M33Three.Outside.Regular.Leaf
