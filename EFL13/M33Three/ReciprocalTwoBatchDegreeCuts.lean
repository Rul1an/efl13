module
public import EFL13.M33Three.ReciprocalTwoBatchRest50
public import EFL13.M33Three.ReciprocalCentreMass
public import EFL13.M33Three.ReciprocalCentreCount
public import EFL13.M33Three.ReciprocalList
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry Finset
set_option maxHeartbeats 4500000
variable {Q : Family}

def good48 : List Shape60 :=
  [(4,4,3,6),(4,4,4,5),(5,3,3,6),(5,4,3,5),(5,4,4,4),(5,5,3,4),
   (5,5,4,3),(5,5,5,2),(6,3,3,5),(6,4,3,4),(6,4,4,3)]
def good50 : List Shape60 :=
  [(4,3,3,6),(4,4,3,5),(4,4,4,4),(5,3,3,5),(5,4,3,4),(5,4,4,3),
   (5,5,3,3),(5,5,4,2),(6,3,3,4),(6,4,3,3),(6,4,4,2)]

def HasCentreType (Q : Family) (types : List Shape60) :=
  ∃ T a b c, Centre60 Q T a b c ∧
    (degree Q a,degree Q b,degree Q c,(away Q T).card) ∈ types

private def hits (p q r : ℕ) (f : ℕ → Prop) [DecidablePred f] :=
  (if f p then 1 else 0) + (if f q then 1 else 0) + (if f r then 1 else 0)

private def cuts (t a b c d e ab ac ad ae gg dd : ℕ) : Prop :=
  if t = 15 then
    14*b + 4*c + 6*ad + 14*ae ≤ 2*d + 18*e + 8*ab + 5*gg
  else
    2*b + 2*c + 4*ae + ad ≤ a + 4*e + ac + gg ∧
    2*b + 2*ae ≤ 2*e + gg ∧
    2*b + 2*c + 4*ae + 2*d ≤ a + 4*e + ac + gg + ad + dd

private instance (t a b c d e ab ac ad ae gg dd : ℕ) :
    Decidable (cuts t a b c d e ab ac ad ae gg dd) := by
  unfold cuts
  split <;> infer_instance

private def localCuts (t a b c d e g : ℕ) :=
  cuts t a b c d e (a*b) (a*c) (a*d) (a*e) (g*(g-1)) (d*(d-1))

private instance (t a b c d e g : ℕ) : Decidable (localCuts t a b c d e g) := by
  unfold localCuts
  infer_instance

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
private theorem localTable : ∀ s : Fin 2, ∀ i j k : Fin 7, 1 ≤ k.val → k.val ≤ j.val →
    j.val ≤ i.val →
    let t := 14 + s.val
    (t * (60 / i.val + 60 / j.val + 60 / k.val) ≤ 780 ∧
     (i.val,j.val,k.val,t+2-(i.val+j.val+k.val)) ∈ (if t=15 then good48 else good50)) ∨
    localCuts t (hits i.val j.val k.val (· = 6)) (hits i.val j.val k.val (· = 5))
      (hits i.val j.val k.val (· = 4)) (hits i.val j.val k.val (· = 3))
      (hits i.val j.val k.val (· ≤ 2)) (hits i.val j.val k.val (5 ≤ ·)) := by
  decide +kernel

private theorem rowCuts {t : ℕ} (ht : t = 15 ∨ t = 14) (lin : Linear Q)
    (num : count Q 3 = t) (A B C D E : Line)
    (a : ∀ p, p ∈ A ↔ degree Q p = 6) (b : ∀ p, p ∈ B ↔ degree Q p = 5)
    (c : ∀ p, p ∈ C ↔ degree Q p = 4) (d : ∀ p, p ∈ D ↔ degree Q p = 3)
    (e : ∀ p, p ∈ E ↔ degree Q p ≤ 2)
    (no : ¬ HasCentreType Q (if t=15 then good48 else good50))
    (T) (h : T ∈ tri Q) :
    localCuts t (T ∩ A).card (T ∩ B).card (T ∩ C).card (T ∩ D).card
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
  have tab := localTable ⟨t-14,by omega⟩ ⟨degree Q p,by omega⟩ ⟨degree Q q,by omega⟩
    ⟨degree Q r,by omega⟩ pos lo hi
  dsimp only at tab
  rw [show 14+(t-14)=t by omega] at tab
  rcases tab with ⟨weight,good⟩|rest
  · have cen : Centre60 Q T p q r :=
      ⟨h,pq,pr,qr,eq,⟨lo,hi⟩,pos,cap,by rw [num]; exact weight,tally⟩
    exfalso
    refine no ⟨T,p,q,r,cen,?_⟩
    rw [show (away Q T).card = t+2-(degree Q p+degree Q q+degree Q r) by omega]
    exact good
  rw [occ A (· = 6) a,occ B (· = 5) b,occ C (· = 4) c,occ D (· = 3) d,
    occ E (· ≤ 2) e,occ (A ∪ B) (5 ≤ ·) g]
  exact rest

private theorem globalCuts {t : ℕ} (ht : t = 15 ∨ t = 14) (lin : Linear Q)
    (num : count Q 3 = t) (A B C D E : Line)
    (a : ∀ p, p ∈ A ↔ degree Q p = 6) (b : ∀ p, p ∈ B ↔ degree Q p = 5)
    (c : ∀ p, p ∈ C ↔ degree Q p = 4) (d : ∀ p, p ∈ D ↔ degree Q p = 3)
    (e : ∀ p, p ∈ E ↔ degree Q p ≤ 2)
    (no : ¬ HasCentreType Q (if t=15 then good48 else good50)) :
    let l := ∑ p ∈ E, degree Q p
    A.card ≤ 4 ∧ A.card+B.card+C.card+D.card+E.card = 13 ∧
    6*A.card+5*B.card+4*C.card+3*D.card+l = 3*t ∧
    l ≤ 2*E.card ∧
    cuts t (6*A.card) (5*B.card) (4*C.card) (3*D.card) l
      (A.card*B.card) (A.card*C.card) (A.card*D.card) (A.card*E.card)
      ((A.card+B.card)*(A.card+B.card-1)) (D.card*(D.card-1)) := by
  have ab : Disjoint A B := disjoint_left.mpr fun p hp h => by
    have := (a p).mp hp; have := (b p).mp h; omega
  have ac : Disjoint A C := disjoint_left.mpr fun p hp h => by
    have := (a p).mp hp; have := (c p).mp h; omega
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
  have bound : ∑ p ∈ E, degree Q p ≤ 2*E.card := by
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
  have total : 6*A.card+5*B.card+4*C.card+3*D.card+(∑ p ∈ E, degree Q p) = 3*t := by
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
    change (tri Q).card = t at num
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,aa,bb,cc,dd,ee,
      sum_const,smul_eq_mul,num,Nat.mul_comm t] at u
    exact u
  refine ⟨small,by omega,total,bound,?_⟩
  have gg := centrePairs lin (A ∪ B)
  rw [card_union_of_disjoint ab] at gg
  have dx := centrePairs lin D
  have point := rowCuts ht lin num A B C D E a b c d e no
  rcases ht with rfl|rfl
  · simp only [localCuts,cuts,ite_true] at point ⊢
    have z := sum_le_sum point
    simp only [sum_add_distrib,← mul_sum,bb,cc,dd,ee,centreCross lin A B ab six,
      centreCross lin A D ad six,centreCross lin A E ae six] at z
    omega
  · simp only [localCuts,cuts,show ¬(14:ℕ)=15 by decide,ite_false] at point ⊢
    have z := sum_le_sum (s:=tri Q) (fun T m => (point T m).1)
    have u := sum_le_sum (s:=tri Q) (fun T m => (point T m).2.1)
    have v := sum_le_sum (s:=tri Q) (fun T m => (point T m).2.2)
    simp only [sum_add_distrib,← mul_sum,aa,bb,cc,dd,ee,centreCross lin A C ac six,
      centreCross lin A D ad six,centreCross lin A E ae six] at z u v
    omega

private def monoCuts (t a b c d e u : ℕ) : Prop :=
  let g := (a+b)*(a+b-1)
  if t = 15 then
    14*(5*b) + 4*(4*c) + 6*(a*d) + 14*(a*e) ≤ 2*(3*d) + 18*u + 8*(a*b) + 5*g
  else
    2*(5*b)+2*(4*c)+4*(a*e)+a*d ≤ 6*a+4*u+a*c+g ∧
    (a ≤ 3 → 2*(5*b)+2*(a*e) ≤ 2*u+g)

private instance (t a b c d e u : ℕ) : Decidable (monoCuts t a b c d e u) := by
  unfold monoCuts
  dsimp only
  split <;> infer_instance

private theorem floorTable : ∀ i : Fin 2, ∀ j : Fin 5, ∀ k : Fin 10, ∀ m : Fin 12,
    let t := 14+i.val
    let a := j.val
    let b := k.val
    let c := m.val
    let d := 3*t - (26+4*a+3*b+2*c)
    a+b+c+d ≤ 13 → 6*a+5*b+4*c+3*d ≤ 3*t →
    monoCuts t a b c d (13-(a+b+c+d)) (3*t-(6*a+5*b+4*c+3*d)) →
    t = 14 ∧ a = 0 ∧ ((b = 3 ∧ c = 3) ∨ (b = 4 ∧ c = 2)) := by
  decide +kernel

private theorem numbers {t a b c d e u : ℕ} (ht : t = 15 ∨ t = 14)
    (small : a ≤ 4) (n : a+b+c+d+e = 13) (mass : 6*a+5*b+4*c+3*d+u = 3*t)
    (limit : u ≤ 2*e)
    (ineq : cuts t (6*a) (5*b) (4*c) (3*d) u (a*b) (a*c) (a*d) (a*e)
      ((a+b)*(a+b-1)) (d*(d-1))) :
    t = 14 ∧ a = 0 ∧ b = 4 ∧ c = 2 ∧ d = 0 ∧ e = 7 ∧ u = 14 := by
  let v := 3*t - (26+4*a+3*b+2*c)
  have vd : v ≤ d := by unfold v; omega
  have monotone : monoCuts t a b c v (13-(a+b+c+v)) (3*t-(6*a+5*b+4*c+3*v)) := by
    have vals : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
    unfold monoCuts
    dsimp only
    unfold cuts at ineq
    split at ineq
    · next eq =>
      rw [ite_eq_left eq]
      rcases vals with rfl|rfl|rfl|rfl|rfl <;> omega
    · next eq =>
      rw [ite_eq_right eq]
      rcases vals with rfl|rfl|rfl|rfl|rfl <;> omega
  have tab := floorTable ⟨t-14,by omega⟩ ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩
  dsimp only at tab
  rw [show 14+(t-14)=t by omega] at tab
  obtain ⟨rfl,rfl,parts⟩ := tab (by omega) (by omega) monotone
  simp only [cuts,show ¬(14:ℕ)=15 by decide,ite_false,zero_mul,zero_add] at ineq
  rcases parts with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have eq : d = 1 := by omega
    subst d
    omega
  omega

private theorem splitDegrees {t : ℕ} (ht : t = 15 ∨ t = 14) (lin : Linear Q)
    (num : count Q 3 = t)
    (no : ¬ HasCentreType Q (if t=15 then good48 else good50)) :
    t = 14 ∧ ∃ H F, Rest50.Profile Q H F := by
  let A := univ.filter (fun p => degree Q p = 6)
  let B := univ.filter (fun p => degree Q p = 5)
  let C := univ.filter (fun p => degree Q p = 4)
  let D := univ.filter (fun p => degree Q p = 3)
  let E := univ.filter (fun p => degree Q p ≤ 2)
  have a : ∀ p, p ∈ A ↔ degree Q p = 6 := by simp [A]
  have b : ∀ p, p ∈ B ↔ degree Q p = 5 := by simp [B]
  have c : ∀ p, p ∈ C ↔ degree Q p = 4 := by simp [C]
  have d : ∀ p, p ∈ D ↔ degree Q p = 3 := by simp [D]
  have e : ∀ p, p ∈ E ↔ degree Q p ≤ 2 := by simp [E]
  obtain ⟨small,n,mass,limit,z⟩ := globalCuts ht lin num A B C D E a b c d e no
  obtain ⟨t14,sa,sb,sc,sd,se,sumE⟩ := numbers ht small n mass limit z
  have two (x) (hx : x ∈ E) : degree Q x = 2 := by
    have bd := sum_le_sum (s:=E.erase x) (g:=fun _ => 2) (f:=degree Q)
      (fun p hp => (e p).mp (mem_erase.mp hp).2)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx] at bd
    have sum := add_sum_erase E (degree Q) hx
    have := (e x).mp hx
    omega
  have values (x) : degree Q x = 2 ∨ degree Q x = 4 ∨ degree Q x = 5 := by
    have low : degree Q x ≤ 2 → degree Q x = 2 := fun l => two x ((e x).mpr l)
    have top := degree_le_six lin x
    have no6 : degree Q x ≠ 6 := fun h =>
      (Nat.ne_of_gt (card_pos.mpr ⟨x,(a x).mpr h⟩)) sa
    have no3 : degree Q x ≠ 3 := fun h =>
      (Nat.ne_of_gt (card_pos.mpr ⟨x,(d x).mpr h⟩)) sd
    omega
  refine ⟨t14,B ∪ C,B,num.trans t14,?_,b,?_,sb,values⟩
  · intro p
    have := values p
    rw [mem_union,b,c]
    omega
  have dis : Disjoint B C := disjoint_left.mpr fun p hp h => by
    have := (b p).mp hp; have := (c p).mp h; omega
  rw [card_union_of_disjoint dis,sb,sc]

theorem reduce48 (lin : Linear Q) (t : count Q 3 = 15) : HasCentreType Q good48 := by
  by_contra no
  have eq := (splitDegrees (Or.inl rfl) lin t no).1
  omega

theorem reduce50 (lin : Linear Q) (t : count Q 3 = 14) (no : ¬ HasCentreType Q good50) :
    ∃ H F, Rest50.Profile Q H F ∧ Rest50.Missing Q := by
  obtain ⟨H,F,h⟩ := (splitDegrees (Or.inr rfl) lin t no).2
  refine ⟨H,F,h,?_⟩
  rintro ⟨T,a,b,c,cen,mem⟩
  apply no
  refine ⟨T,a,b,c,cen,?_⟩
  have sub : [(4,4,4,4),(5,4,4,3),(5,5,4,2)] ⊆ good50 := by decide
  exact sub mem

end EFL13M33Three.Outside
