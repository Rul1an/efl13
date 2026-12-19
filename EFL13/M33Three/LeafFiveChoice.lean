module
public import EFL13.M33Three.LeafFiveOffer
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Five
variable {G : Rel5} {x y u v : Duo} {t : Matrix5} {a b d e : I}

structure Choice (G : Rel5) (x y u v : Duo) (t : Matrix5) : Prop where
  row : ∀ i, checkRow (tab (0,0) x y u v i) (t i)
  symm : ∀ i j, t i j = t j i
  safe : ∀ i j, G i j → t i j = none → Spare G i
  matching : ∀ i j k, G i j → G i k → t i j = none → t i k = none → j = k

theorem ofCheck (symm : ∀ i j, G i j → G j i) (irr : ∀ i, ¬ G i i)
    (ab : Keep G a b) (de : Keep G d e) (h : check x y u v a b d e t)
    (ad : a ≠ d) (ae : a ≠ e) (bd : b ≠ d) (be : b ≠ e) : Choice G x y u v t := by
  refine ⟨h.1,fun i j => (h.2 i j).1,?_,?_⟩
  · intro i j m gap
    rcases (h.2 i j).2.mp gap with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (irr _ m).elim
    · exact (ab m).1
    · exact (ab (symm _ _ m)).2
    · exact (de m).1
    · exact (de (symm _ _ m)).2
  intro i j k m n p q
  have g := (h.2 i j).2.mp p
  have f := (h.2 i k).2.mp q
  have := irr i
  unfold vacant at g f
  grind only

theorem chooseMatrix (ok : menu x y u v) (symm : ∀ i j, G i j → G j i) (irr : ∀ i, ¬ G i i)
    (two : Twice G 0) (tail : ∃ i j, i ≠ 0 ∧ j ≠ 0 ∧ G i j) :
    ∃ t, Choice G x y u v t := by
  obtain ⟨A,B⟩ := offer symm irr two tail
  have usePair {a b d e : I} (s : Keep G a b ∧ Keep G d e)
      (j : ∃ t, check x y u v a b d e t) (dis : a ≠ d ∧ a ≠ e ∧ b ≠ d ∧ b ≠ e) :
      ∃ t, Choice G x y u v t := by
    obtain ⟨t,h⟩ := j
    exact ⟨t,ofCheck symm irr s.1 s.2 h dis.1 dis.2.1 dis.2.2.1 dis.2.2.2⟩
  rcases ok with ⟨_,_,_,_,⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃,h₄,h₅⟩⟩
  · rcases A with m|m|m
    · exact usePair m h₁ (by decide)
    · exact usePair m h₂ (by decide)
    · exact usePair m h₃ (by decide)
  rcases B with m|m|m|m|m
  · exact usePair m h₁ (by decide)
  · exact usePair m h₂ (by decide)
  · exact usePair m h₃ (by decide)
  · exact usePair m h₄ (by decide)
  · exact usePair m h₅ (by decide)
end Five
end EFL13M33Three.Outside.Regular.Leaf
