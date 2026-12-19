module
public import EFL13.M33Three.QuadNineFree
public import EFL13.M33Three.QuadNineOrder
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL
set_option maxHeartbeats 2600000
abbrev Rows := Fin 4 → Finset Line

structure Extra (Y : Line) (p : Lab) (u : Shade) (C D : Finset Line) : Prop where
  singles : C.card = 1 → D.card = 1 → 7 ≤ (free Y p u C ∪ free Y p u D).card
  doubles : C.card = 2 → D.card = 2 → 3 ≤ (free Y p u C).card ∧
    3 ≤ (free Y p u D).card ∧ 4 ≤ (free Y p u C ∪ free Y p u D).card

structure Good (Y : Line) (p : Lab) (u : Shade) (R : Rows) : Prop where
  lab : Set.InjOn p (↑Y : Set Point)
  rain : ∀ i, Rainbow p u (R i)
  extra : Extra Y p u (R 2) (R 3)

/-- Only ordered pairs of matchings (4,4) and (k,k) are tested.
No disjointness between the two pairs is assumed. -/
def Bank (Y : Line) : Prop :=
  ∀ A B C D : Finset Line, Row Y A → Row Y B → A.card = 4 → B.card = 4 → Disjoint A B →
    Row Y C → Row Y D → C.card = D.card → (C.card = 1 ∨ C.card = 2 ∨ C.card = 4) →
    Disjoint C D → ∃ p u, Set.InjOn p (↑Y : Set Point) ∧ Rainbow p u A ∧ Rainbow p u B ∧
      Rainbow p u C ∧ Rainbow p u D ∧ Extra Y p u C D

variable {Y : Line} {p : Lab} {u : Shade} {C D : Finset Line}

theorem Rainbow.shrink (h : Rainbow p u D) (sub : C ⊆ D) : Rainbow p u C :=
  ⟨h.separate.mono sub,fun e m => h.spare e (sub m)⟩

theorem Bank.reduce (bank : Bank Y) (nine : Y.card = 9) (R : Rows)
    (edges : ∀ i, Row Y (R i)) (ab : Disjoint (R 0) (R 1)) (cd : Disjoint (R 2) (R 3)) :
    ∃ p u, Good Y p u R := by
  obtain ⟨A,B,a,b,ma,mb,sa,sb,off⟩ := extendPair nine (edges 0) (edges 1) ab
  have finish (p : Lab) (u : Shade) (lab : Set.InjOn p (↑Y : Set Point))
      (h0 : Rainbow p u A) (h1 : Rainbow p u B) (h2 : Rainbow p u (R 2))
      (h3 : Rainbow p u (R 3)) (extra : Extra Y p u (R 2) (R 3)) : ∃ p u, Good Y p u R := by
    refine ⟨p,u,lab,?_,extra⟩
    intro i
    have split : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases split with rfl|rfl|rfl|rfl
    · exact h0.shrink a
    · exact h1.shrink b
    · exact h2
    · exact h3
  by_cases small : (R 2).card = (R 3).card ∧ ((R 2).card = 1 ∨ (R 2).card = 2)
  · obtain ⟨p,u,lab,h0,h1,h2,h3,extra⟩ :=
      bank A B _ _ ma mb sa sb off (edges 2) (edges 3) small.1 (by omega) cd
    exact finish p u lab h0 h1 h2 h3 extra
  · obtain ⟨C,D,c,d,mc,md,sc,sd,dis⟩ := extendPair nine (edges 2) (edges 3) cd
    obtain ⟨p,u,lab,h0,h1,h2,h3,_⟩ :=
      bank A B C D ma mb sa sb off mc md (sc.trans sd.symm) (.inr (.inr sc)) dis
    apply finish p u lab h0 h1 (h2.shrink c) (h3.shrink d)
    constructor <;> intro i j <;> exfalso <;> omega

theorem Extra.bounds (h : Extra Y p u C D)
    (c : lo C.card ≤ (free Y p u C).card) (d : lo D.card ≤ (free Y p u D).card) :
    boost C.card D.card ≤ (free Y p u C).card ∧ boost D.card C.card ≤ (free Y p u D).card ∧
    bonus C.card D.card ≤ (free Y p u C ∪ free Y p u D).card := by
  by_cases b : C.card = 2 ∧ D.card = 2
  · have dbl := h.doubles b.1 b.2
    rw [b.1,b.2]
    exact dbl
  have rev : ¬(D.card = 2 ∧ C.card = 2) := fun r => b r.symm
  unfold boost bonus
  rw [ite_eq_right b,ite_eq_right rev,ite_eq_right b]
  refine ⟨c,d,?_⟩
  split
  · next v => exact h.singles v.1 v.2
  · exact Nat.zero_le _

end EFL13M33Three.QuadNine
