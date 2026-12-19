module
public import EFL13.M33Three.ReciprocalTwoBatchNine48
@[expose] public section

namespace EFL13M33Three.Outside.Eight50
open EFL13Geometry Finset
set_option maxHeartbeats 4400000
variable {Q : Family}

def types : List Shape60 :=
  [(4,3,3,6),(4,4,3,5),(4,4,4,4),(5,3,3,5),(5,4,3,4),(5,4,4,3),(5,5,3,3),(6,3,3,4)]

private theorem each (f r : ℕ) (hf : f ≤ 3) (hr : r ≤ 2) :
    2*f+r ≤ 2+f*(f-1)+f*r ∧ (2≤f → 1≤r → 2*f+r < 2+f*(f-1)+f*r) := by
  rcases (show f=0 ∨ f=1 ∨ f=2 ∨ f=3 by omega) with rfl|rfl|rfl|rfl <;> omega

theorem no554 {H F : Line} (lin : Linear Q) (p : Rest50.Profile Q H F) :
    ¬ HasCentreType Q [(5,5,4,2)] := by
  rintro ⟨U,a,b,c,h,mem⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  obtain ⟨da,db,dc,_⟩ := mem
  let K := H \ F
  have size : K.card = 2 := by
    unfold K
    rw [card_sdiff_of_subset p.sub,p.high,p.top]
  have four (x) (m : x ∈ K) : degree Q x = 4 := by
    have := (p.heavy x).mp (mem_sdiff.mp m).1
    have := mt (p.five x).mpr (mem_sdiff.mp m).2
    have := p.values x
    omega
  have dis : Disjoint F K := disjoint_left.mpr fun _ m v => (mem_sdiff.mp v).2 m
  have df := centreUniform (Q:=Q) F 5 (fun x => (p.five x).mp)
  have dk := centreUniform (Q:=Q) K 4 four
  have budget := centrePairs lin F
  have cross := Nine48.centreCrossLE lin F K dis
  let left (T : Line) := 2*(T ∩ F).card + (T ∩ K).card
  let right (T : Line) :=
    2 + (T ∩ F).card * ((T ∩ F).card - 1) + (T ∩ F).card*(T ∩ K).card
  have point (T : Line) (t : T ∈ tri Q) :=
    each (T ∩ F).card (T ∩ K).card
      ((card_le_card inter_subset_left).trans_eq (mem_filter.mp t).2)
      ((card_le_card inter_subset_right).trans_eq size)
  have f2 : 2 ≤ (U ∩ F).card := by
    have sub : ({a,b} : Line) ⊆ U ∩ F :=
      insert_subset (mem_inter.mpr ⟨by simp [h.shape],(p.five a).mpr da⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨by simp [h.shape],(p.five b).mpr db⟩))
    have := card_le_card sub
    rwa [card_pair h.ab] at this
  have k1 : 1 ≤ (U ∩ K).card :=
    card_pos.mpr ⟨c,mem_inter.mpr ⟨by simp [h.shape],
      mem_sdiff.mpr ⟨(p.heavy c).mpr (by omega),mt (p.five c).mp (by omega)⟩⟩⟩
  have lt : (∑ T ∈ tri Q, left T) < ∑ T ∈ tri Q, right T :=
    sum_lt_sum (fun T m => (point T m).1) ⟨U,h.mem,(point U h.mem).2 f2 k1⟩
  unfold left right at lt
  have sz : (tri Q).card = 14 := p.size
  rw [sum_add_distrib,← mul_sum,df,dk,sum_add_distrib,sum_add_distrib,sum_const,
      smul_eq_mul,sz,p.top,size] at lt
  rw [p.top] at budget
  rw [p.top,size] at cross
  omega

theorem missing {H F : Line} (lin : Linear Q) (p : Rest50.Profile Q H F)
    (no : ¬ HasCentreType Q types) : Rest50.Missing Q := by
  rintro ⟨T,a,b,c,h,mem⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with m|m|m
  · exact no ⟨T,a,b,c,h,by rw [m]; decide⟩
  · exact no ⟨T,a,b,c,h,by rw [m]; decide⟩
  · exact no554 lin p ⟨T,a,b,c,h,by rw [m]; decide⟩


def bound (a b c e ad ac ae bc bd gg : ℕ) : Prop :=
  3*(a+b) + 2*(a+b+c) + 2*ae ≤
    2*a + 4*e + 4*ac + ad + 3*gg + 3*bc + bd

def localBound (a b c d e g : ℕ) :=
  bound a b c e (a*d) (a*c) (a*e) (b*c) (b*d) (g*(g-1))

private instance (a b c d e g : ℕ) : Decidable (localBound a b c d e g) := by
  unfold localBound bound
  infer_instance

private def hits (p q r : ℕ) (f : ℕ → Prop) [DecidablePred f] :=
  (if f p then 1 else 0) + (if f q then 1 else 0) + (if f r then 1 else 0)

private theorem localTable : ∀ i j k : Fin 7, 1 ≤ k.val → k.val ≤ j.val →
    j.val ≤ i.val →
    (14 * (60 / i.val + 60 / j.val + 60 / k.val) ≤ 780 ∧
     (i.val,j.val,k.val,16-(i.val+j.val+k.val)) ∈ types) ∨
    localBound (hits i.val j.val k.val (· = 6)) (hits i.val j.val k.val (· = 5))
      (hits i.val j.val k.val (· = 4)) (hits i.val j.val k.val (· = 3))
      (hits i.val j.val k.val (· ≤ 2)) (hits i.val j.val k.val (5 ≤ ·)) := by
  decide +kernel

theorem rowCut (lin : Linear Q)
    (num : count Q 3 = 14) (A B C D E : Line)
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
    rw [show (away Q T).card = 16-(degree Q p+degree Q q+degree Q r) by omega]
    exact good
  rw [occ A (· = 6) a,occ B (· = 5) b,occ C (· = 4) c,occ D (· = 3) d,
    occ E (· ≤ 2) e,occ (A ∪ B) (5 ≤ ·) g]
  exact rest

theorem globalCut (lin : Linear Q)
    (num : count Q 3 = 14) (A B C D E : Line)
    (a : ∀ p, p ∈ A ↔ degree Q p = 6) (b : ∀ p, p ∈ B ↔ degree Q p = 5)
    (c : ∀ p, p ∈ C ↔ degree Q p = 4) (d : ∀ p, p ∈ D ↔ degree Q p = 3)
    (e : ∀ p, p ∈ E ↔ degree Q p ≤ 2)
    (no : ¬ HasCentreType Q types) :
    let l := ∑ p ∈ E, degree Q p
    A.card ≤ 2 ∧ A.card+B.card+C.card+D.card+E.card = 13 ∧
    6*A.card+5*B.card+4*C.card+3*D.card+l = 42 ∧
    l ≤ 2*E.card ∧
    bound (6*A.card) (5*B.card) (4*C.card) l
      (A.card*D.card) (A.card*C.card) (A.card*E.card) (B.card*C.card)
      (B.card*D.card) ((A.card+B.card)*(A.card+B.card-1)) := by
  have ab : Disjoint A B := disjoint_left.mpr fun p hp h => by
    have := (a p).mp hp; have := (b p).mp h; omega
  have ac : Disjoint A C := disjoint_left.mpr fun p hp h => by
    have := (a p).mp hp; have := (c p).mp h; omega
  have ad : Disjoint A D := disjoint_left.mpr fun p hp h => by
    have := (a p).mp hp; have := (d p).mp h; omega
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
  have total : 6*A.card+5*B.card+4*C.card+3*D.card+(∑ p ∈ E, degree Q p) = 42 := by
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
    change (tri Q).card = 14 at num
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,aa,bb,cc,dd,ee,
      sum_const,smul_eq_mul,num] at u
    exact u
  have boundSix (T) (m : T ∈ tri Q) :
      2*(T ∩ A).card ≤ 2 + (T ∩ A).card*((T ∩ A).card-1) := by
    have h := (card_le_card (inter_subset_left : T ∩ A ⊆ T)).trans_eq (mem_filter.mp m).2
    rcases (show (T ∩ A).card=0 ∨ (T ∩ A).card=1 ∨ (T ∩ A).card=2 ∨ (T ∩ A).card=3
      by omega) with v|v|v|v <;> rw [v] <;> decide
  have limit6 := sum_le_sum boundSix
  have total6 : (tri Q).card = 14 := num
  rw [← mul_sum,aa,sum_add_distrib,sum_const,smul_eq_mul,total6] at limit6
  have all6 := centrePairs lin A
  have smaller : A.card ≤ 2 := by
    by_contra! h
    rcases (show A.card=3 ∨ A.card=4 by omega) with eq|eq <;>
      rw [eq] at limit6 all6 <;> omega
  refine ⟨smaller,by omega,total,limit,?_⟩
  have gg := centrePairs lin (A ∪ B)
  rw [card_union_of_disjoint ab] at gg
  have crossC := Nine48.centreCrossLE lin B C bc
  have crossD := Nine48.centreCrossLE lin B D bd
  have point := rowCut lin num A B C D E a b c d e no
  unfold localBound bound at point
  have z := sum_le_sum point
  simp only [sum_add_distrib,← mul_sum,aa,bb,cc,ee,centreCross lin A D ad six,
    centreCross lin A C ac six,centreCross lin A E ae six] at z
  unfold bound
  omega



private def countBound (a b c d e u : ℕ) :=
  bound (6*a) (5*b) (4*c) u (a*d) (a*c) (a*e) (b*c) (b*d)
    ((a+b)*(a+b-1))

private instance (a b c d e u : ℕ) : Decidable (countBound a b c d e u) := by
  unfold countBound bound
  infer_instance

/-- At fixed a,b,c the lower endpoint for d is sufficient. -/
private theorem endpointTable : ∀ i : Fin 3, ∀ j : Fin 9, ∀ k : Fin 11,
    let a := i.val
    let b := j.val
    let c := k.val
    let d := 16 - (4*a+3*b+2*c)
    a+b+c+d ≤ 13 → 6*a+5*b+4*c+3*d ≤ 42 →
    countBound a b c d (13-(a+b+c+d)) (42-(6*a+5*b+4*c+3*d)) →
    a=0 ∧ b=4 ∧ c=2 := by
  decide +kernel

theorem numbers {a b c d e u : ℕ}
    (small : a ≤ 2) (n : a+b+c+d+e = 13) (mass : 6*a+5*b+4*c+3*d+u = 42)
    (limit : u ≤ 2*e)
    (ineq : bound (6*a) (5*b) (4*c) u (a*d) (a*c) (a*e) (b*c) (b*d)
      ((a+b)*(a+b-1))) :
    a=0 ∧ b=4 ∧ c=2 ∧ d=0 ∧ e=7 ∧ u=14 := by
  let v := 16 - (4*a+3*b+2*c)
  have vd : v ≤ d := by unfold v; omega
  let z := d-v
  have ed : d = v+z := by unfold z; omega
  have bz := Nat.mul_le_mul_right z (show 3*a+b ≤ 12 by omega)
  rw [Nat.add_mul,Nat.mul_assoc] at bz
  have low : countBound a b c v (e+z) (u+3*z) := by
    unfold countBound bound
    unfold bound at ineq
    rw [ed,Nat.mul_add b v z,Nat.mul_add a v z] at ineq
    rw [Nat.mul_add a e z]
    omega
  rw [show e+z = 13-(a+b+c+v) by omega,show u+3*z = 42-(6*a+5*b+4*c+3*v) by omega] at low
  have tab := endpointTable ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩
  obtain ⟨rfl,rfl,rfl⟩ := tab (show a+b+c+v ≤ 13 by omega) (show 6*a+5*b+4*c+3*v ≤ 42 by omega) low
  simp only [bound,zero_mul,zero_add] at ineq
  omega

theorem profile (lin : Linear Q) (num : count Q 3 = 14)
    (no : ¬ HasCentreType Q types) : ∃ H F, Rest50.Profile Q H F := by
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
  obtain ⟨small,n,mass,limit,z⟩ := globalCut lin num A B C D E a b c d e no
  obtain ⟨sa,sb,sc,sd,se,sumE⟩ := numbers small n mass limit z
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
  refine ⟨B ∪ C,B,num,?_,b,?_,sb,values⟩
  · intro p
    have := values p
    rw [mem_union,b,c]
    omega
  have dis : Disjoint B C := disjoint_left.mpr fun p hp h => by
    have := (b p).mp hp; have := (c p).mp h; omega
  rw [card_union_of_disjoint dis,sb,sc]

theorem reduce50 (lin : Linear Q) (t : count Q 3 = 14) :
    HasCentreType Q types ∨ ∃ H F, Rest50.Profile Q H F ∧ Rest50.Missing Q := by
  by_cases h : HasCentreType Q types
  · exact .inl h
  obtain ⟨H,F,p⟩ := profile lin t h
  exact .inr ⟨H,F,p,missing lin p h⟩

end EFL13M33Three.Outside.Eight50
