module
public import EFL13.M33Three.PaintedLeaf
@[expose] public section

namespace EFLWordCover
open EFLPaintedLeaf
def shorts := EFLTree.shortMasks 13
def Excludes (ms : List Nat) (w : Nat) : Prop :=
  ∀ a ∈ shorts, w.testBit a = true → (ms.all fun m => keep m a) = false

def checked (m w : Nat) :=
  shorts.all fun a => !w.testBit a || !(keep m a)

theorem empty : Excludes [] 0 := by
  intro a _ h
  simp at h

theorem cons {m v ms w} (single : checked m v = true) (rest : Excludes ms w) :
    Excludes (m :: ms) (v ||| w) := by
  intro a ha bit
  rw [Nat.testBit_or] at bit
  simp only [List.all_cons]
  rcases Bool.or_eq_true_iff.mp bit with h | h
  · have t := List.all_eq_true.mp single a ha
    simp [h] at t
    simp [t]
  · simp [rest a ha h]

def fast (ms : List Nat) (gs : List (List Nat)) (painted blocked allShortBits : Nat) :=
  decide (gs.length ≤ 13) && gs.all (fun g => classOK g 0 []) &&
    (paintedBits gs == painted) && ms.all painted.testBit &&
    (allShortBits &&& (painted ||| blocked) == allShortBits)

theorem accepts_of_fast {ms gs} {p b u : Nat}
    (hu : shorts.all u.testBit = true) (hb : Excludes ms b) (h : fast ms gs p b u = true) :
    accepts ms gs p = true := by
  simp only [fast,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨prior,eq⟩ := h
  simp only [accepts,Bool.and_eq_true,beq_iff_eq]
  refine ⟨prior,List.all_eq_true.mpr ?_⟩
  intro a ha
  have yes := List.all_eq_true.mp hu a ha
  have ev := congrArg (fun t : Nat => t.testBit a) eq
  simp only [Nat.testBit_and,Nat.testBit_or,yes,Bool.true_and] at ev
  rcases Bool.or_eq_true_iff.mp ev with hp | hb'
  · simp [hp]
  · simp [hb a ha hb']
end EFLWordCover
