module
public import EFL13.M33Three.LeafPentStretch
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
variable {x y z p : P} {U V W T D F : Line} {B S : Family} {f : Line → Line}
namespace Round
variable {a b : P → P} {O : Line} {t i j : ℕ} {u : ℕ → P}

def still (O : Line) (a : P → P) := O.filter (fun p => a p = p)

theorem memStill {p : P} : p ∈ still O a ↔ p ∈ O ∧ a p = p := mem_filter

theorem Board.takeAway {S : Line} (g : Board O a b) (h : Board S a b) : Board (O \ S) a b where
  aInv := g.aInv
  bInv := g.bInv
  ac p m := by
    obtain ⟨i,n⟩ := mem_sdiff.mp m
    exact mem_sdiff.mpr ⟨g.ac p i,fun e => n (g.aInv p ▸ h.ac _ e)⟩
  bc p m := by
    obtain ⟨i,n⟩ := mem_sdiff.mp m
    exact mem_sdiff.mpr ⟨g.bc p i,fun e => n (g.bInv p ▸ h.bc _ e)⟩
  apart p m := g.apart p (mem_sdiff.mp m).1

theorem stillDiff {S : Line} (sub : S ⊆ O) (f : P → P) :
    (still (O \ S) f).card = (still O f).card - (still S f).card := by
  have eq : still (O \ S) f = still O f \ still S f := by
    ext x; simp only [memStill,mem_sdiff]; tauto
  rw [eq]
  apply card_sdiff_of_subset
  exact filter_subset_filter _ sub

theorem Trail.board (h : Trail O a b t u) (g : Board O a b)
    (ae : t % 2 = 0 → a (u t) = u t)
    (be : b (u 0) = u 0 ∧ (t % 2 = 1 → b (u t) = u t) ∨ t % 2 = 1 ∧ b (u 0) = u t) :
    Board (track u t) a b := by
  refine ⟨g.aInv,g.bInv,?_,?_,fun p hp => g.apart p (h.sub hp)⟩
  · intro p m
    obtain ⟨i,n,rfl⟩ := memTrack.mp m
    by_cases c : i = t ∧ t % 2 = 0
    · exact memTrack.mpr ⟨i,n,by rw [c.1,ae c.2]⟩
    obtain ⟨j,l,_,r⟩ := h.left g n (by omega)
    exact memTrack.mpr ⟨j,l,r.symm⟩
  intro p m
  obtain ⟨i,n,rfl⟩ := memTrack.mp m
  by_cases z : i = 0
  · subst i
    rcases be with ⟨e,_⟩|⟨_,e⟩
    · exact memTrack.mpr ⟨0,Nat.zero_le _,e.symm⟩
    exact memTrack.mpr ⟨t,le_rfl,e.symm⟩
  by_cases c : i = t ∧ t % 2 = 1
  · rw [c.1]
    rcases be with ⟨_,e⟩|⟨_,e⟩
    · exact memTrack.mpr ⟨t,le_rfl,(e c.2).symm⟩
    exact memTrack.mpr ⟨0,Nat.zero_le _,(g.bInv _).symm.trans (congrArg b e)⟩
  obtain ⟨j,l,_,_,r⟩ := h.right g n (by omega) (by omega)
  exact memTrack.mpr ⟨j,l,r.symm⟩

theorem Trail.onlyEnds (h : Trail O a b t u) (g : Board O a b) {p : P}
    (m : p ∈ still (track u t) b) : p = u 0 ∨ t % 2 = 1 ∧ p = u t := by
  obtain ⟨j,d⟩ := memStill.mp m
  obtain ⟨i,n,rfl⟩ := memTrack.mp j
  by_cases z : i = 0
  · exact .inl (congrArg _ z)
  by_cases c : i = t ∧ t % 2 = 1
  · exact .inr ⟨c.2,congrArg _ c.1⟩
  obtain ⟨k,l,_,ne,r⟩ := h.right g n (by omega) (by omega)
  exact (ne (h.uniq k i l n (r.symm.trans d))).elim

theorem Trail.onlyLast (h : Trail O a b t u) (g : Board O a b) {p : P}
    (m : p ∈ still (track u t) a) : t % 2 = 0 ∧ p = u t := by
  obtain ⟨j,d⟩ := memStill.mp m
  obtain ⟨i,n,rfl⟩ := memTrack.mp j
  by_cases c : i = t ∧ t % 2 = 0
  · exact ⟨c.2,congrArg _ c.1⟩
  obtain ⟨k,l,ne,r⟩ := h.left g n (by omega)
  exact (ne (h.uniq k i l n (r.symm.trans d))).elim

end Round
end Pent
end EFL13M33Three.Outside.Regular.Leaf
