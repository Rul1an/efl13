module
public import EFL13.M33Three.ReciprocalTwoBatchDegreeCuts
@[expose] public section

namespace EFL13M33Three.Outside.Nine48
open EFL13Geometry Finset
set_option maxHeartbeats 4000000
variable {Q : Family}

/-- Two disjoint point sets contribute at most one incidence per cross pair. -/
theorem centreCrossLE (lin : Linear Q) (P R : Line) (dis : Disjoint P R) :
    (∑ T ∈ tri Q, (T ∩ P).card * (T ∩ R).card) ≤ P.card * R.card := by
  have point (p) (hp : p ∈ P) :
      (∑ T ∈ (tri Q).filter (p ∈ ·), (T ∩ R).card) ≤ R.card := by
    have out : p ∉ R := disjoint_left.mp dis hp
    let L := (tri Q).filter (p ∈ ·)
    have sub : (L.biUnion fun T => T ∩ R) ⊆ R := by
      intro q h
      obtain ⟨_,_,u⟩ := mem_biUnion.mp h
      exact (mem_inter.mp u).2
    have budget := card_le_card sub
    rw [card_biUnion] at budget
    · exact budget
    intro T m U n ne
    obtain ⟨l,xl⟩ := mem_filter.mp m
    obtain ⟨r,xr⟩ := mem_filter.mp n
    have strip (X : Line) : X ∩ R ⊆ X.erase p := by
      intro y h
      obtain ⟨i,j⟩ := mem_inter.mp h
      exact mem_erase.mpr ⟨fun e => out (e ▸ j),i⟩
    exact (punctured_disjoint lin p (mem_filter.mp l).1 (mem_filter.mp r).1 xl xr ne).mono
      (strip T) (strip U)
  have row (T : Line) :
      (T ∩ P).card * (T ∩ R).card =
      ∑ p ∈ P, if p ∈ T then (T ∩ R).card else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,filter_mem_eq_inter,inter_comm P T]
  simp_rw [row]
  rw [sum_comm]
  simp_rw [← sum_filter]
  simpa only [sum_const,smul_eq_mul] using sum_le_sum point


def types : List Shape60 :=
  [(4,4,3,6),(4,4,4,5),(5,3,3,6),(5,4,3,5),(5,4,4,4),(5,5,3,4),
   (5,5,5,2),(6,3,3,5),(6,4,3,4)]

def bound (a b c d e ab ac ae bc bd gg : ℕ) : Prop :=
  12*(a+b) + 8*(a+b+c) + 5*ae ≤
    6*a + 4*d + 16*e + 3*ab + 15*ac + 12*gg + 12*bc + 3*bd

def localBound (a b c d e g : ℕ) :=
  bound a b c d e (a*b) (a*c) (a*e) (b*c) (b*d) (g*(g-1))

private instance (a b c d e g : ℕ) : Decidable (localBound a b c d e g) := by
  unfold localBound bound
  infer_instance

private def hits (p q r : ℕ) (f : ℕ → Prop) [DecidablePred f] :=
  (if f p then 1 else 0) + (if f q then 1 else 0) + (if f r then 1 else 0)

private theorem localTable : ∀ i j k : Fin 7, 1 ≤ k.val → k.val ≤ j.val →
    j.val ≤ i.val →
    (15 * (60 / i.val + 60 / j.val + 60 / k.val) ≤ 780 ∧
     (i.val,j.val,k.val,17-(i.val+j.val+k.val)) ∈ types) ∨
    localBound (hits i.val j.val k.val (· = 6)) (hits i.val j.val k.val (· = 5))
      (hits i.val j.val k.val (· = 4)) (hits i.val j.val k.val (· = 3))
      (hits i.val j.val k.val (· ≤ 2)) (hits i.val j.val k.val (5 ≤ ·)) := by
  decide +kernel

theorem rowCut (lin : Linear Q)
    (num : count Q 3 = 15) (A B C D E : Line)
    (a : ∀ p, p ∈ A ↔ degree Q p = 6) (b : ∀ p, p ∈ B ↔ degree Q p = 5)
    (c : ∀ p, p ∈ C ↔ degree Q p = 4) (d : ∀ p, p ∈ D ↔ degree Q p = 3)
    (e : ∀ p, p ∈ E ↔ degree Q p ≤ 2)
    (no : ¬ HasCentreType Q types)
    (T) (h : T ∈ tri Q) :
    localBound (T ∩ A).card (T ∩ B).card (T ∩ C).card (T ∩ D).card
      (T ∩ E).card (T ∩ (A ∪ B)).card := by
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
  have tab := localTable ⟨degree Q p,by omega⟩ ⟨degree Q q,by omega⟩
    ⟨degree Q r,by omega⟩ pos lo hi
  dsimp only at tab
  rcases tab with ⟨weight,good⟩|rest
  · have cen : Centre60 Q T p q r :=
      ⟨h,pq,pr,qr,eq,⟨lo,hi⟩,pos,cap,by rw [num]; exact weight,tally⟩
    exfalso
    refine no ⟨T,p,q,r,cen,?_⟩
    rw [show (away Q T).card = 17-(degree Q p+degree Q q+degree Q r) by omega]
    exact good
  rw [occ A (· = 6) a,occ B (· = 5) b,occ C (· = 4) c,occ D (· = 3) d,
    occ E (· ≤ 2) e,occ (A ∪ B) (5 ≤ ·) g]
  exact rest

theorem globalCut (lin : Linear Q)
    (num : count Q 3 = 15) (A B C D E : Line)
    (a : ∀ p, p ∈ A ↔ degree Q p = 6) (b : ∀ p, p ∈ B ↔ degree Q p = 5)
    (c : ∀ p, p ∈ C ↔ degree Q p = 4) (d : ∀ p, p ∈ D ↔ degree Q p = 3)
    (e : ∀ p, p ∈ E ↔ degree Q p ≤ 2)
    (no : ¬ HasCentreType Q types) :
    let l := ∑ p ∈ E, degree Q p
    A.card ≤ 4 ∧ A.card+B.card+C.card+D.card+E.card = 13 ∧
    6*A.card+5*B.card+4*C.card+3*D.card+l = 45 ∧
    l ≤ 2*E.card ∧
    bound (6*A.card) (5*B.card) (4*C.card) (3*D.card) l
      (A.card*B.card) (A.card*C.card) (A.card*E.card) (B.card*C.card)
      (B.card*D.card) ((A.card+B.card)*(A.card+B.card-1)) := by
  have ab : Disjoint A B := disjoint_left.mpr fun p hp h => by
    have := (a p).mp hp; have := (b p).mp h; omega
  have ac : Disjoint A C := disjoint_left.mpr fun p hp h => by
    have := (a p).mp hp; have := (c p).mp h; omega
  have bc : Disjoint B C := disjoint_left.mpr fun p hp h => by
    have := (b p).mp hp; have := (c p).mp h; omega
  have bd : Disjoint B D := disjoint_left.mpr fun p hp h => by
    have := (b p).mp hp; have := (d p).mp h; omega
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
  have total : 6*A.card+5*B.card+4*C.card+3*D.card+(∑ p ∈ E, degree Q p) = 45 := by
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
    change (tri Q).card = 15 at num
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,aa,bb,cc,dd,ee,
      sum_const,smul_eq_mul,num] at u
    exact u
  refine ⟨small,by omega,total,limit,?_⟩
  have gg := centrePairs lin (A ∪ B)
  rw [card_union_of_disjoint ab] at gg
  have crossC := centreCrossLE lin B C bc
  have crossD := centreCrossLE lin B D bd
  have point := rowCut lin num A B C D E a b c d e no
  unfold localBound bound at point
  have z := sum_le_sum point
  simp only [sum_add_distrib,← mul_sum,aa,bb,cc,dd,ee,centreCross lin A B ab six,
    centreCross lin A C ac six,centreCross lin A E ae six] at z
  unfold bound
  omega


private def countBound (a b c d e u : ℕ) :=
  bound (6*a) (5*b) (4*c) (3*d) u (a*b) (a*c) (a*e) (b*c) (b*d)
    ((a+b)*(a+b-1))

private instance (a b c d e u : ℕ) : Decidable (countBound a b c d e u) := by
  unfold countBound bound
  infer_instance

/-- At fixed a,b,c the lower endpoint for d is sufficient. -/
private theorem endpointTable : ∀ i : Fin 5, ∀ j : Fin 10, ∀ k : Fin 12,
    let a := i.val
    let b := j.val
    let c := k.val
    let d := 19 - (4*a+3*b+2*c)
    a+b+c+d ≤ 13 → 6*a+5*b+4*c+3*d ≤ 45 →
    ¬ countBound a b c d (13-(a+b+c+d)) (45-(6*a+5*b+4*c+3*d)) := by
  decide +kernel

theorem impossible {a b c d e u : ℕ}
    (small : a ≤ 4) (n : a+b+c+d+e = 13) (mass : 6*a+5*b+4*c+3*d+u = 45)
    (limit : u ≤ 2*e)
    (ineq : bound (6*a) (5*b) (4*c) (3*d) u (a*b) (a*c) (a*e) (b*c) (b*d)
      ((a+b)*(a+b-1))) : False := by
  let v := 19 - (4*a+3*b+2*c)
  have vd : v ≤ d := by unfold v; omega
  let z := d-v
  have ed : d = v+z := by unfold z; omega
  have bz := Nat.mul_le_mul_right z (show 5*a+3*b ≤ 36 by omega)
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc] at bz
  have low : countBound a b c v (e+z) (u+3*z) := by
    unfold countBound bound
    unfold bound at ineq
    rw [ed,Nat.mul_add b v z] at ineq
    rw [Nat.mul_add a e z]
    omega
  rw [show e+z = 13-(a+b+c+v) by omega,show u+3*z = 45-(6*a+5*b+4*c+3*v) by omega] at low
  have tab := endpointTable ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩
  exact tab (show a+b+c+v ≤ 13 by omega) (show 6*a+5*b+4*c+3*v ≤ 45 by omega) low

/-- Nine centre types suffice for fifteen triples. -/
theorem reduce48 (lin : Linear Q) (t : count Q 3 = 15) : HasCentreType Q types := by
  by_contra no
  let A := univ.filter (fun p => degree Q p = 6)
  let B := univ.filter (fun p => degree Q p = 5)
  let C := univ.filter (fun p => degree Q p = 4)
  let D := univ.filter (fun p => degree Q p = 3)
  let E := univ.filter (fun p => degree Q p ≤ 2)
  obtain ⟨small,n,mass,limit,z⟩ := globalCut lin t A B C D E
    (by simp [A]) (by simp [B]) (by simp [C]) (by simp [D]) (by simp [E]) no
  exact impossible small n mass limit z

end EFL13M33Three.Outside.Nine48
