module
public import EFL13.M33Three.ReciprocalLow
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry Finset
set_option maxHeartbeats 6400000
variable {Q : Family}

def large17 : List Shape60 :=
  [(5,5,3,6),(6,5,3,5),(6,6,3,4),(5,4,4,6),(6,4,4,5),(5,5,4,5),
    (6,5,4,4),(6,6,4,3),(5,5,5,4),(6,5,5,3),(6,6,5,2),(6,6,6,1)]
private def countAt17 (p q r : ℕ) (f : ℕ → Prop) [DecidablePred f] :=
  (if f p then 1 else 0) + (if f q then 1 else 0) + (if f r then 1 else 0)


private def quota17 (x y w v : ℕ) : Prop :=
  x+y ≤ w+v ∧ x*(x-1) ≤ 2*v

private instance (x y w v : ℕ) : Decidable (quota17 x y w v) := by
  unfold quota17
  exact inferInstance

private theorem table17 : ∀ i j k : Fin 7, 1 ≤ k.val → k.val ≤ j.val → j.val ≤ i.val →
    (17 * (60 / i.val + 60 / j.val + 60 / k.val) ≤ 780 ∧
     (i.val,j.val,k.val,19-(i.val+j.val+k.val)) ∈ large17) ∨
    quota17 (countAt17 i.val j.val k.val (· = 6)) (countAt17 i.val j.val k.val (· = 5))
      (countAt17 i.val j.val k.val (· ≤ 3)) (countAt17 i.val j.val k.val (· ≤ 2)) := by
  decide +kernel

theorem point17 (lin : Linear Q) (t : count Q 3 = 17) (A B L R : Line)
    (a : ∀ p, p ∈ A ↔ degree Q p = 6) (b : ∀ p, p ∈ B ↔ degree Q p = 5)
    (l : ∀ p, p ∈ L ↔ degree Q p ≤ 3) (z : ∀ p, p ∈ R ↔ degree Q p ≤ 2)
    (no : ¬ ∃ T a b c, Centre60 Q T a b c ∧
      (degree Q a,degree Q b,degree Q c,(away Q T).card) ∈ large17)
    (T) (h : T ∈ tri Q) :
    (T ∩ A).card + (T ∩ B).card ≤ (T ∩ L).card + (T ∩ R).card ∧
    (T ∩ A).card * ((T ∩ A).card - 1) ≤ 2 * (T ∩ R).card := by
  obtain ⟨p,q,r,pq,pr,qr,e,lo,hi⟩ := ordered60 h
  have pos : 1 ≤ degree Q r := card_pos.mpr ⟨T,mem_filter.mpr ⟨h,by simp [e]⟩⟩
  have cap := degree_le_six lin p
  have tally := hits_exact lin h
  have sum3 (f : Fin 13 → ℕ) : (∑ x ∈ T, f x) = f p + f q + f r := by
    simp [e,pq,pr,qr,Nat.add_assoc]
  rw [sum3] at tally
  have occ (D : Line) (f : ℕ → Prop) [DecidablePred f] (d : ∀ i, i ∈ D ↔ f (degree Q i)) :
      (T ∩ D).card = countAt17 (degree Q p) (degree Q q) (degree Q r) f := by
    have eq : T ∩ D = T.filter (fun i => f (degree Q i)) := by
      ext i
      simp only [mem_inter,mem_filter,d]
    rw [eq,card_filter,sum3]
    rfl
  rcases table17 ⟨degree Q p,by omega⟩ ⟨degree Q q,by omega⟩
      ⟨degree Q r,by omega⟩ pos lo hi with ⟨weight,good⟩ | quota
  · have cen : Centre60 Q T p q r :=
      ⟨h,pq,pr,qr,e,⟨lo,hi⟩,pos,cap,by rw [t]; exact weight,tally⟩
    exfalso
    refine no ⟨T,p,q,r,cen,?_⟩
    rw [show (away Q T).card = 19-(degree Q p+degree Q q+degree Q r) by omega]
    exact good
  · change quota17 (T ∩ A).card (T ∩ B).card (T ∩ L).card (T ∩ R).card
    rw [occ A (· = 6) a, occ B (· = 5) b, occ L (· ≤ 3) l, occ R (· ≤ 2) z]
    exact quota

theorem manyLow17 (lin : Linear Q) (L : Line) (l : ∀ p, p ∈ L ↔ degree Q p ≤ 3)
    (p : Fin 13) (hp : 5 ≤ degree Q p)
    (need : ∀ T ∈ tri Q, p ∈ T → 1 ≤ (T ∩ L).card) : degree Q p ≤ L.card := by
  let S := (tri Q).filter (p ∈ ·)
  let f := fun T : Line => T ∩ L
  have one (T) (m : T ∈ S) : 1 ≤ (f T).card := by
    obtain ⟨ht,pt⟩ := mem_filter.mp m
    exact need T (mem_filter.mp m).1 (mem_filter.mp m).2
  have dis (T) (m : T ∈ S) (U) (j : U ∈ S) (ne : T ≠ U) : Disjoint (f T) (f U) := by
    have sub (M) : f M ⊆ M.erase p := by
      intro x u
      obtain ⟨a,b⟩ := mem_inter.mp u
      exact mem_erase.mpr ⟨by rintro rfl;have := (l _).mp b; omega,a⟩
    exact Disjoint.mono (sub T) (sub U)
      (EFL13M33Three.punctured_disjoint lin p (mem_filter.mp (mem_filter.mp m).1).1
        (mem_filter.mp (mem_filter.mp j).1).1 (mem_filter.mp m).2 (mem_filter.mp j).2 ne)
  have sub : S.biUnion f ⊆ L := by
    intro x u
    obtain ⟨T,_,b⟩ := mem_biUnion.mp u
    exact (mem_inter.mp b).2
  have bd := card_le_card sub
  rw [card_biUnion dis] at bd
  have b := (sum_le_sum one).trans bd
  rw [sum_const,smul_eq_mul] at b
  change S.card ≤ L.card
  omega

end EFL13M33Three.Outside
