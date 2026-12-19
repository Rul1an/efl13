module
public import EFL13.M33Three.ReciprocalAddress
@[expose] public section
namespace EFL13M33Three.Outside.SmallBook.Seven
open EFL13Geometry EFL13Completion EFLMask Finset
variable {Q : Family}
set_option maxHeartbeats 6400000

def Marked (r : Arms Q) (i : I) (t : Duo) :=
  ∃ a b c d, apart i a b c d ∧ Hold r i a b ∧ Hold r i c d ∧ duo a b c d = t
def EdgeAt (r : Arms Q) (i : I) (e : ℕ) :=
  ∃ a b, a ≠ b ∧ Hold r i a b ∧ edge a b = e

theorem marked_edges {r : Arms Q} {i : I} {t : Duo} (m : Marked r i t) :
    EdgeAt r i t.1 ∧ EdgeAt r i t.2 := by
  obtain ⟨a,b,c,d,sep,ab,cd,rfl⟩ := m
  have one : EdgeAt r i (edge a b) := ⟨a,b,sep.2.2.1,ab,rfl⟩
  have two : EdgeAt r i (edge c d) := ⟨c,d,sep.2.2.2.2.2.1,cd,rfl⟩
  rcases le_total (edge a b) (edge c d) with h|h
  · simpa only [duo,min_eq_left h,max_eq_right h] using And.intro one two
  · simpa only [duo,min_eq_right h,max_eq_left h] using And.intro two one

theorem unique_edge (lin : EFL13Geometry.Linear Q) {r : Arms Q} {i j : I} {e : ℕ}
    (m : EdgeAt r i e) (n : EdgeAt r j e) : i = j := by
  obtain ⟨a,b,ne,ab,rfl⟩ := m
  obtain ⟨c,d,neq,cd,eq⟩ := n
  have key : ∀ a b c d : I, a ≠ b → c ≠ d → edge c d = edge a b →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by decide +kernel
  let A : Line := {r.l i,r.h a,r.h b}
  let B : Line := {r.l j,r.h c,r.h d}
  have same : A = B := by
    by_contra diff
    have both : r.h a ∈ B ∧ r.h b ∈ B := by
      rcases key a b c d ne neq eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [B]
    have dis := EFL13M33Three.punctured_disjoint lin (r.h a) (mem_filter.mp ab).1
      (mem_filter.mp cd).1 (by simp) both.1 diff
    have n : r.h b ≠ r.h a := fun e => ne (r.injH e.symm)
    exact disjoint_left.mp dis (mem_erase.mpr ⟨n,by simp⟩) (mem_erase.mpr ⟨n,both.2⟩)
  have lh (k) : r.l i ≠ r.h k := fun e => r.lower i (e.symm ▸ r.upper k)
  have x : r.l i ∈ B := same ▸ (show r.l i ∈ A by simp [A])
  exact r.injL (by simpa [B,lh] using x)

theorem select (lin : EFL13Geometry.Linear Q) (r : Arms Q) (size : (upper18 Q).card = 7)
    (shape : ∀ T ∈ tri Q, (upper18 Q ∩ T).card = 2)
    (low : ∀ x ∈ (upper18 Q)ᶜ, degree Q x = 3)
    (one : Hold r 0 1 2) (two : Hold r 0 3 4) :
    ∃ f : I → Duo, f 0 = start ∧ ∀ i, Marked r i (f i) ∧ f i ∈ choices i := by
  have pick (i : I) : ∃ t, (i = 0 → t = start) ∧ Marked r i t ∧ t ∈ choices i := by
    by_cases h : i = 0
    · subst i
      exact ⟨start,fun _ => rfl,⟨1,2,3,4,by unfold apart; decide,one,two,rfl⟩,by decide⟩
    obtain ⟨a,b,c,d,s,ab,cd⟩ := twoHands lin r size shape low i
    exact ⟨_,fun e => (h e).elim,⟨a,b,c,d,s,ab,cd,rfl⟩,enough i a b c d s⟩
  choose f good using pick
  exact ⟨f,(good 0).1 rfl,fun i => (good i).2⟩
end EFL13M33Three.Outside.SmallBook.Seven
