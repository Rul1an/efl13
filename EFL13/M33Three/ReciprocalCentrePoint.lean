module
public import EFL13.M33Three.ReciprocalBankSeven
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry EFL13Completion Finset
set_option maxHeartbeats 3200000

def goodFour : List Shape60 := [(6,4,4,7),(5,5,4,7),(6,5,4,6),(5,5,5,6)]

private def centreCount (p q r : ℕ) (f : ℕ → Prop) [DecidablePred f] :=
  (if f p then 1 else 0) + (if f q then 1 else 0) + (if f r then 1 else 0)

private def centreQuota (x y z w : ℕ) : Prop :=
  let u := 2*(x*w) + 2*y + z + x*z
  u ≤ 4 ∧ 4*u+2*x ≤ 16+2*(x*w)+x*y ∧
  4*u+2*x ≤ 16+2*(x*w)+y*(y-1) ∧ 2*(x*z)+x*y ≤ 2*x

private instance (x y z w : ℕ) : Decidable (centreQuota x y z w) := by
  unfold centreQuota
  exact inferInstance

private theorem centreTable : ∀ i j k : Fin 7, 1 ≤ k.val → k.val ≤ j.val → j.val ≤ i.val →
    (19 * (60 / i.val + 60 / j.val + 60 / k.val) ≤ 780 ∧
     (i.val,j.val,k.val,21-(i.val+j.val+k.val)) ∈ goodFour) ∨
    centreQuota (centreCount i.val j.val k.val (· = 6)) (centreCount i.val j.val k.val (· = 5))
      (centreCount i.val j.val k.val (· = 4)) (centreCount i.val j.val k.val (· ≤ 3)) := by
  decide +kernel

theorem centrePoint {Q : Family} (lin : Linear Q) (t : count Q 3 = 19) (A B C L : Line)
    (a : ∀ p, p ∈ A ↔ degree Q p = 6) (b : ∀ p, p ∈ B ↔ degree Q p = 5)
    (c : ∀ p, p ∈ C ↔ degree Q p = 4) (l : ∀ p, p ∈ L ↔ degree Q p ≤ 3)
    (no : ¬ ∃ T a b c, Centre60 Q T a b c ∧
      (degree Q a,degree Q b,degree Q c,(away Q T).card) ∈ goodFour)
    (T) (h : T ∈ tri Q) :
    let x := (T ∩ A).card
    let y := (T ∩ B).card
    let z := (T ∩ C).card
    let w := (T ∩ L).card
    let u := 2*(x*w) + 2*y + z + x*z
    u ≤ 4 ∧ 4*u+2*x ≤ 16+2*(x*w)+x*y ∧
    4*u+2*x ≤ 16+2*(x*w)+y*(y-1) ∧ 2*(x*z)+x*y ≤ 2*x := by
  obtain ⟨p,q,r,pq,pr,qr,e,lo,hi⟩ := ordered60 h
  have pos : 1 ≤ degree Q r := card_pos.mpr ⟨T,mem_filter.mpr ⟨h,by simp [e]⟩⟩
  have cap := degree_le_six lin p
  have tally := hits_exact lin h
  have sum3 (f : Fin 13 → ℕ) : (∑ x ∈ T, f x) = f p + f q + f r := by
    simp [e,pq,pr,qr,Nat.add_assoc]
  rw [sum3] at tally
  have occ (D : Line) (f : ℕ → Prop) [DecidablePred f] (d : ∀ i, i ∈ D ↔ f (degree Q i)) :
      (T ∩ D).card = centreCount (degree Q p) (degree Q q) (degree Q r) f := by
    have eq : T ∩ D = T.filter (fun i => f (degree Q i)) := by
      ext i
      simp only [mem_inter,mem_filter,d]
    rw [eq,card_filter,sum3]
    rfl
  rcases centreTable ⟨degree Q p,by omega⟩ ⟨degree Q q,by omega⟩
      ⟨degree Q r,by omega⟩ pos lo hi with ⟨weight,good⟩ | quota
  · have cen : Centre60 Q T p q r :=
      ⟨h,pq,pr,qr,e,⟨lo,hi⟩,pos,cap,by rw [t]; exact weight,tally⟩
    exfalso
    refine no ⟨T,p,q,r,cen,?_⟩
    rw [show (away Q T).card = 21-(degree Q p+degree Q q+degree Q r) by omega]
    exact good
  · change centreQuota (T ∩ A).card (T ∩ B).card (T ∩ C).card (T ∩ L).card
    rw [occ A (· = 6) a, occ B (· = 5) b, occ C (· = 4) c, occ L (· ≤ 3) l]
    exact quota

end EFL13M33Three.Outside
