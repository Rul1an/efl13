module
public import EFL13.M33Three.ReciprocalTwoBatchNine48
@[expose] public section

namespace EFL13M33Three.Outside.Thirteen46
open EFL13Geometry Finset
set_option maxHeartbeats 4000000
variable {Q : Family}

def types : List Shape60 :=
  [(4,4,4,6),(5,4,3,6),(5,4,4,5),(5,5,3,5),(5,5,4,4),(5,5,5,3),
   (6,4,3,5),(6,4,4,4),(6,5,3,4),(6,5,5,2),(6,6,5,1),(6,6,6,0),(6,6,3,3)]

/-- The two last inequalities are doubled to count ordered pairs. -/
def bound (a b c d e ab ad ae gg hh : ℕ) : Prop :=
  6*(a+b) + 2*(a+b+c) + 6*ae + 3*ad ≤ 6*a + 4*d + 10*e + 6*ab + 3*gg ∧
  6*(a+b) + 14*(a+b+c) ≤ 10*d + 22*e + 9*hh ∧
  6*(a+b) + 2*(a+b+c) ≤ 4*d + 10*e + 9*gg

def localBound (a b c d e g h : ℕ) :=
  bound a b c d e (a*b) (a*d) (a*e) (g*(g-1)) (h*(h-1))

private instance (a b c d e g h : ℕ) : Decidable (localBound a b c d e g h) := by
  unfold localBound bound
  infer_instance

private def hits (p q r : ℕ) (f : ℕ → Prop) [DecidablePred f] :=
  (if f p then 1 else 0) + (if f q then 1 else 0) + (if f r then 1 else 0)

private theorem localTable : ∀ i j k : Fin 7, 1 ≤ k.val → k.val ≤ j.val →
    j.val ≤ i.val →
    (16 * (60 / i.val + 60 / j.val + 60 / k.val) ≤ 780 ∧
     (i.val,j.val,k.val,18-(i.val+j.val+k.val)) ∈ types) ∨
    localBound (hits i.val j.val k.val (· = 6)) (hits i.val j.val k.val (· = 5))
      (hits i.val j.val k.val (· = 4)) (hits i.val j.val k.val (· = 3))
      (hits i.val j.val k.val (· ≤ 2)) (hits i.val j.val k.val (5 ≤ ·))
      (hits i.val j.val k.val (4 ≤ ·)) := by
  decide +kernel

theorem rowCut (lin : Linear Q)
    (num : count Q 3 = 16) (A B C D E : Line)
    (a : ∀ p, p ∈ A ↔ degree Q p = 6) (b : ∀ p, p ∈ B ↔ degree Q p = 5)
    (c : ∀ p, p ∈ C ↔ degree Q p = 4) (d : ∀ p, p ∈ D ↔ degree Q p = 3)
    (e : ∀ p, p ∈ E ↔ degree Q p ≤ 2)
    (no : ¬ HasCentreType Q types)
    (T) (h : T ∈ tri Q) :
    localBound (T ∩ A).card (T ∩ B).card (T ∩ C).card (T ∩ D).card
      (T ∩ E).card (T ∩ (A ∪ B)).card (T ∩ (A ∪ B ∪ C)).card := by
  obtain ⟨p,q,r,pq,pr,qr,eq,lo,hi⟩ := ordered60 h
  have pos : 1 ≤ degree Q r := card_pos.mpr ⟨T,mem_filter.mpr ⟨h,by simp [eq]⟩⟩
  have cap := degree_le_six lin p
  have tally := hits_exact lin h
  have sum3 (f : Fin 13 → ℕ) : (∑ x ∈ T, f x) = f p + f q + f r := by
    simp [eq,pq,pr,qr,Nat.add_assoc]
  rw [sum3] at tally
  have occ (U : Line) (f : ℕ → Prop) [DecidablePred f] (m : ∀ i, i ∈ U ↔ f (degree Q i)) :
      (T ∩ U).card = hits (degree Q p) (degree Q q) (degree Q r) f := by
    have ee : T ∩ U = T.filter (fun i => f (degree Q i)) := by
      ext i
      simp only [mem_inter,mem_filter,m]
    rw [ee,card_filter,sum3]
    rfl
  have g : ∀ i, i ∈ A ∪ B ↔ 5 ≤ degree Q i := by
    intro i
    rw [mem_union,a,b]
    have := degree_le_six lin i
    omega
  have u : ∀ i, i ∈ A ∪ B ∪ C ↔ 4 ≤ degree Q i := by
    intro i
    rw [mem_union,g,c]
    omega
  have tab := localTable ⟨degree Q p,by omega⟩ ⟨degree Q q,by omega⟩
    ⟨degree Q r,by omega⟩ pos lo hi
  dsimp only at tab
  rcases tab with ⟨weight,good⟩|rest
  · have cen : Centre60 Q T p q r :=
      ⟨h,pq,pr,qr,eq,⟨lo,hi⟩,pos,cap,by rw [num]; exact weight,tally⟩
    exfalso
    refine no ⟨T,p,q,r,cen,?_⟩
    rw [show (away Q T).card = 18-(degree Q p+degree Q q+degree Q r) by omega]
    exact good
  rw [occ A (· = 6) a,occ B (· = 5) b,occ C (· = 4) c,occ D (· = 3) d,
    occ E (· ≤ 2) e,occ (A ∪ B) (5 ≤ ·) g,occ (A ∪ B ∪ C) (4 ≤ ·) u]
  exact rest

theorem globalCut (lin : Linear Q)
    (num : count Q 3 = 16) (A B C D E : Line)
    (a : ∀ p, p ∈ A ↔ degree Q p = 6) (b : ∀ p, p ∈ B ↔ degree Q p = 5)
    (c : ∀ p, p ∈ C ↔ degree Q p = 4) (d : ∀ p, p ∈ D ↔ degree Q p = 3)
    (e : ∀ p, p ∈ E ↔ degree Q p ≤ 2)
    (no : ¬ HasCentreType Q types) :
    let l := ∑ p ∈ E, degree Q p
    A.card ≤ 4 ∧ A.card+B.card+C.card+D.card+E.card = 13 ∧
    6*A.card+5*B.card+4*C.card+3*D.card+l = 48 ∧
    l ≤ 2*E.card ∧
    bound (6*A.card) (5*B.card) (4*C.card) (3*D.card) l
      (A.card*B.card) (A.card*D.card) (A.card*E.card)
      ((A.card+B.card)*(A.card+B.card-1))
      ((A.card+B.card+C.card)*(A.card+B.card+C.card-1)) := by
  have ab : Disjoint A B := disjoint_left.mpr fun p hp h => by
    have := (a p).mp hp; have := (b p).mp h; omega
  have ac : Disjoint A C := disjoint_left.mpr fun p hp h => by
    have := (a p).mp hp; have := (c p).mp h; omega
  have bc : Disjoint B C := disjoint_left.mpr fun p hp h => by
    have := (b p).mp hp; have := (c p).mp h; omega
  have abc : Disjoint (A ∪ B) C := disjoint_union_left.mpr ⟨ac,bc⟩
  have ad : Disjoint A D := disjoint_left.mpr fun p hp h => by
    have := (a p).mp hp; have := (d p).mp h; omega
  have ae : Disjoint A E := disjoint_left.mpr fun p hp h => by
    have := (a p).mp hp; have := (e p).mp h; omega
  have six : ∀ p ∈ A, degree Q p = 6 := fun p => (a p).mp
  have aa := centreUniform (Q:=Q) A 6 six
  have bb := centreUniform (Q:=Q) B 5 (fun p => (b p).mp)
  have cc := centreUniform (Q:=Q) C 4 (fun p => (c p).mp)
  have dd := centreUniform (Q:=Q) D 3 (fun p => (d p).mp)
  have ee : ∑ T ∈ tri Q, (T ∩ E).card = ∑ p ∈ E, degree Q p := by
    simp_rw [inter_comm _ E]
    exact (incidence Q E).symm
  have limit : ∑ p ∈ E, degree Q p ≤ 2*E.card := by
    have u := sum_le_sum (s:=E) (fun p hp => (e p).mp hp)
    simpa only [sum_const,smul_eq_mul,Nat.mul_comm] using u
  let L := D ∪ E
  have l : ∀ p, p ∈ L ↔ degree Q p ≤ 3 := by
    intro p
    rw [show L = D ∪ E by rfl,mem_union,d,e]
    omega
  have de : Disjoint D E := disjoint_left.mpr fun p hp h => by
    have := (d p).mp hp; have := (e p).mp h; omega
  obtain ⟨all,small,_,_⟩ := centreCountLe lin (by omega) A B C L a b c l
  have lc : L.card = D.card + E.card := card_union_of_disjoint de
  have total : 6*A.card+5*B.card+4*C.card+3*D.card+(∑ p ∈ E, degree Q p) = 48 := by
    have partition (T : Line) (m : T ∈ tri Q) :
        (T ∩ A).card + (T ∩ B).card + (T ∩ C).card + (T ∩ D).card + (T ∩ E).card = 3 := by
      have each (p : Fin 13) (_ : p ∈ T) :
          (if p ∈ A then 1 else 0) + (if p ∈ B then 1 else 0) +
          (if p ∈ C then 1 else 0) + (if p ∈ D then 1 else 0) + (if p ∈ E then 1 else 0) = 1 := by
        simp only [a,b,c,d,e]
        have := degree_le_six lin p
        split_ifs <;> omega
      have u := sum_congr rfl each
      simp only [sum_add_distrib,← card_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,
        mul_one,(mem_filter.mp m).2] at u
      exact u
    have u := sum_congr rfl partition
    change (tri Q).card = 16 at num
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,aa,bb,cc,dd,ee,
      sum_const,smul_eq_mul,num] at u
    exact u
  refine ⟨small,by omega,total,limit,?_⟩
  have gg := centrePairs lin (A ∪ B)
  rw [card_union_of_disjoint ab] at gg
  have hh := centrePairs lin (A ∪ B ∪ C)
  rw [card_union_of_disjoint abc,card_union_of_disjoint ab] at hh
  have point := rowCut lin num A B C D E a b c d e no
  unfold localBound bound at point
  have z := sum_le_sum (s:=tri Q) (fun T m => (point T m).1)
  have u := sum_le_sum (s:=tri Q) (fun T m => (point T m).2.1)
  have v := sum_le_sum (s:=tri Q) (fun T m => (point T m).2.2)
  simp only [sum_add_distrib,← mul_sum,aa,bb,cc,dd,ee,centreCross lin A B ab six,
    centreCross lin A D ad six,centreCross lin A E ae six] at z u v
  unfold bound
  omega


private def countBound (a b c d e u : ℕ) :=
  bound (6*a) (5*b) (4*c) (3*d) u (a*b) (a*d) (a*e)
    ((a+b)*(a+b-1)) ((a+b+c)*(a+b+c-1))

private instance (a b c d e u : ℕ) : Decidable (countBound a b c d e u) := by
  unfold countBound bound
  infer_instance

/-- At fixed a,b,c the lower endpoint for d is sufficient. -/
private theorem endpointTable : ∀ i : Fin 5, ∀ j : Fin 10, ∀ k : Fin 13,
    let a := i.val
    let b := j.val
    let c := k.val
    let d := 22 - (4*a+3*b+2*c)
    a+b+c+d ≤ 13 → 6*a+5*b+4*c+3*d ≤ 48 →
    ¬ countBound a b c d (13-(a+b+c+d)) (48-(6*a+5*b+4*c+3*d)) := by
  decide +kernel

theorem impossible {a b c d e u : ℕ}
    (small : a ≤ 4) (n : a+b+c+d+e = 13) (mass : 6*a+5*b+4*c+3*d+u = 48)
    (limit : u ≤ 2*e)
    (ineq : bound (6*a) (5*b) (4*c) (3*d) u (a*b) (a*d) (a*e)
      ((a+b)*(a+b-1)) ((a+b+c)*(a+b+c-1))) : False := by
  let v := 22 - (4*a+3*b+2*c)
  have vd : v ≤ d := by unfold v; omega
  let z := d-v
  have ed : d = v+z := by unfold z; omega
  have bz := Nat.mul_le_mul_right z small
  have low : countBound a b c v (e+z) (u+3*z) := by
    unfold countBound bound
    unfold bound at ineq
    rw [ed,Nat.mul_add a v z] at ineq
    rw [Nat.mul_add a e z]
    omega
  rw [show e+z = 13-(a+b+c+v) by omega,show u+3*z = 48-(6*a+5*b+4*c+3*v) by omega] at low
  have tab := endpointTable ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩
  exact tab (show a+b+c+v ≤ 13 by omega) (show 6*a+5*b+4*c+3*v ≤ 48 by omega) low

/-- Thirteen centre types suffice for sixteen triples. -/
theorem reduce46 (lin : Linear Q) (t : count Q 3 = 16) : HasCentreType Q types := by
  by_contra no
  let A := univ.filter (fun p => degree Q p = 6)
  let B := univ.filter (fun p => degree Q p = 5)
  let C := univ.filter (fun p => degree Q p = 4)
  let D := univ.filter (fun p => degree Q p = 3)
  let E := univ.filter (fun p => degree Q p ≤ 2)
  obtain ⟨small,n,mass,limit,z⟩ := globalCut lin t A B C D E
    (by simp [A]) (by simp [B]) (by simp [C]) (by simp [D]) (by simp [E]) no
  exact impossible small n mass limit z

end EFL13M33Three.Outside.Thirteen46
