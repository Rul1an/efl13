module
public import EFL13.M33Three.ReciprocalFork18
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry Finset
set_option maxHeartbeats 3200000

def goodSeven : List Shape60 :=
  [(5,4,4,7),(6,4,4,6),(5,5,4,6),(6,5,4,5),(6,6,4,4),(5,5,5,5),(6,5,5,4)]

/-- The extra three units are counted on every broad triple. -/
def bonus18 (Q : Family) (T : Line) : ℕ :=
  if T ⊆ upper18 Q ∧ ∃ x ∈ T, 4 < degree Q x then 3 else 0

theorem bonus18_exists {Q : Family} (n : ¬ narrow18 Q) :
    ∃ T ∈ tri Q, 3 ≤ bonus18 Q T := by
  unfold narrow18 at n
  push Not at n
  obtain ⟨T,ht,sub,x,hx,dx⟩ := n
  exact ⟨T,ht,by simp [bonus18,sub,show ∃ y ∈ T, 4 < degree Q y from ⟨x,hx,dx⟩]⟩

private def countAt18 (p q r : ℕ) (f : ℕ → Prop) [DecidablePred f] :=
  (if f p then 1 else 0) + (if f q then 1 else 0) + (if f r then 1 else 0)

private def quota18 (x y z w d : ℕ) : Prop :=
  let v := 3*(x*w) + 3*y + 2*z + x*z
  v + d ≤ 6 ∧ 2*v+3*x ≤ 12+3*(x*w) ∧ 2*v+2*z+2*d ≤ 12+2*(x*z)+z*(z-1)

private instance (x y z w d : ℕ) : Decidable (quota18 x y z w d) := by
  unfold quota18
  exact inferInstance

private theorem centreTable18 : ∀ i j k : Fin 7, 1 ≤ k.val → k.val ≤ j.val → j.val ≤ i.val →
    (18 * (60 / i.val + 60 / j.val + 60 / k.val) ≤ 780 ∧
     (i.val,j.val,k.val,20-(i.val+j.val+k.val)) ∈ goodSeven) ∨
    quota18 (countAt18 i.val j.val k.val (· = 6)) (countAt18 i.val j.val k.val (· = 5))
      (countAt18 i.val j.val k.val (· = 4)) (countAt18 i.val j.val k.val (· ≤ 3))
      (if 4 ≤ k.val ∧ 4 < i.val then 3 else 0) := by
  decide +kernel

theorem centrePoint18 {Q : Family} (lin : Linear Q) (t : count Q 3 = 18) (A B C L : Line)
    (a : ∀ p, p ∈ A ↔ degree Q p = 6) (b : ∀ p, p ∈ B ↔ degree Q p = 5)
    (c : ∀ p, p ∈ C ↔ degree Q p = 4) (l : ∀ p, p ∈ L ↔ degree Q p ≤ 3)
    (no : ¬ ∃ T a b c, Centre60 Q T a b c ∧
      (degree Q a,degree Q b,degree Q c,(away Q T).card) ∈ goodSeven)
    (T) (h : T ∈ tri Q) :
    let x := (T ∩ A).card
    let y := (T ∩ B).card
    let z := (T ∩ C).card
    let w := (T ∩ L).card
    let v := 3*(x*w) + 3*y + 2*z + x*z
    v + bonus18 Q T ≤ 6 ∧ 2*v+3*x ≤ 12+3*(x*w) ∧
      2*v+2*z+2*bonus18 Q T ≤ 12+2*(x*z)+z*(z-1) := by
  obtain ⟨p,q,r,pq,pr,qr,e,lo,hi⟩ := ordered60 h
  have pos : 1 ≤ degree Q r := card_pos.mpr ⟨T,mem_filter.mpr ⟨h,by simp [e]⟩⟩
  have cap := degree_le_six lin p
  have tally := hits_exact lin h
  have sum3 (f : Fin 13 → ℕ) : (∑ x ∈ T, f x) = f p + f q + f r := by
    simp [e,pq,pr,qr,Nat.add_assoc]
  rw [sum3] at tally
  have occ (D : Line) (f : ℕ → Prop) [DecidablePred f] (d : ∀ i, i ∈ D ↔ f (degree Q i)) :
      (T ∩ D).card = countAt18 (degree Q p) (degree Q q) (degree Q r) f := by
    have eq : T ∩ D = T.filter (fun i => f (degree Q i)) := by
      ext i
      simp only [mem_inter,mem_filter,d]
    rw [eq,card_filter,sum3]
    rfl
  have eqBonus : bonus18 Q T = if 4 ≤ degree Q r ∧ 4 < degree Q p then 3 else 0 := by
    unfold bonus18
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨sub,x,mx,dx⟩
      refine ⟨upper18_iff.mp (sub (show r ∈ T by simp [e])),?_⟩
      simp only [e,mem_insert,mem_singleton] at mx
      rcases mx with rfl|rfl|rfl <;> omega
    · rintro ⟨low,big⟩
      refine ⟨?_,p,by simp [e],big⟩
      intro x mx
      apply upper18_iff.mpr
      simp only [e,mem_insert,mem_singleton] at mx
      rcases mx with rfl|rfl|rfl <;> omega
  rcases centreTable18 ⟨degree Q p,by omega⟩ ⟨degree Q q,by omega⟩
      ⟨degree Q r,by omega⟩ pos lo hi with ⟨weight,good⟩ | quota
  · have cen : Centre60 Q T p q r :=
      ⟨h,pq,pr,qr,e,⟨lo,hi⟩,pos,cap,by rw [t]; exact weight,tally⟩
    exfalso
    refine no ⟨T,p,q,r,cen,?_⟩
    rw [show (away Q T).card = 20-(degree Q p+degree Q q+degree Q r) by omega]
    exact good
  · change quota18 (T ∩ A).card (T ∩ B).card (T ∩ C).card (T ∩ L).card (bonus18 Q T)
    rw [occ A (· = 6) a, occ B (· = 5) b, occ C (· = 4) c, occ L (· ≤ 3) l,eqBonus]
    exact quota

end EFL13M33Three.Outside
