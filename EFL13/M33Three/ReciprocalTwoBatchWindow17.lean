module
public import EFL13.M33Three.ReciprocalTwoBatchBetter17
public import EFL13.M33Three.ReciprocalTwoBatchLowMass17
public import EFL13.M33Three.ReciprocalTwoBatchSixTwice
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry Finset
set_option maxHeartbeats 6400000
variable {Q : Family}

theorem pivot17 (lin : Linear Q) (t : count Q 3 = 17) (peak : ∃ p, 5 ≤ degree Q p) :
    ∃ T a b c, Centre60 Q T a b c ∧
      (degree Q a,degree Q b,degree Q c,(away Q T).card) ∈ large17 := by
  by_contra no
  let A : Line := univ.filter (fun p => degree Q p = 6)
  let B : Line := univ.filter (fun p => degree Q p = 5)
  let C : Line := univ.filter (fun p => degree Q p = 4)
  let L : Line := univ.filter (fun p => degree Q p ≤ 3)
  let R : Line := univ.filter (fun p => degree Q p ≤ 2)
  have a (p) : p ∈ A ↔ degree Q p = 6 := by simp [A]
  have b (p) : p ∈ B ↔ degree Q p = 5 := by simp [B]
  have c (p) : p ∈ C ↔ degree Q p = 4 := by simp [C]
  have l (p) : p ∈ L ↔ degree Q p ≤ 3 := by simp [L]
  have r (p) : p ∈ R ↔ degree Q p ≤ 2 := by simp [R]
  have pt := point17 lin t A B L R a b l r no
  have enough (p) (hp : 5 ≤ degree Q p) : degree Q p ≤ L.card := by
    apply manyLow17 lin L l p hp
    intro T ht h
    have low := (pt T ht).1
    have sub : T ∩ R ⊆ T ∩ L := by
      intro x m
      obtain ⟨i,j⟩ := mem_inter.mp m
      exact mem_inter.mpr ⟨i,(l x).mpr (by have := (r x).mp j; omega)⟩
    have := card_le_card sub
    have d := degree_le_six lin p
    by_cases v : degree Q p = 6
    · have hpos := card_pos.mpr (show (T ∩ A).Nonempty from ⟨p,mem_inter.mpr ⟨h,(a p).mpr v⟩⟩)
      omega
    have hpos := card_pos.mpr (show (T ∩ B).Nonempty from ⟨p,mem_inter.mpr ⟨h,(b p).mpr (by omega)⟩⟩)
    omega
  obtain ⟨p,hp⟩ := peak
  have five := hp.trans (enough p hp)
  have six : 0 < A.card → 6 ≤ L.card := by
    intro pos
    obtain ⟨x,hx⟩ := card_pos.mp pos
    have dx := (a x).mp hx
    have := enough x (by omega)
    omega
  obtain ⟨eq,lim,bd,_⟩ := centreCountLe lin (by omega) A B C L a b c l
  obtain ⟨tot,low⟩ := lowMass17 lin t A B C L R a b c l r
  have ua := centreUniform A 6 (fun x m => (a x).mp m)
  have ub := centreUniform B 5 (fun x m => (b x).mp m)
  have pairs := sixTwice lin A (fun x m => (a x).mp m)
  have u := sum_le_sum (s:=tri Q) (fun T h => (pt T h).1)
  have v := sum_le_sum (s:=tri Q) (fun T h => (pt T h).2)
  rw [sum_add_distrib,ua,ub,sum_add_distrib] at u
  rw [pairs,← mul_sum] at v
  have cases : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4 := by omega
  rcases cases with d|d|d|d|d <;> rw [d] at v <;> omega

theorem window17 (lin : Linear Q) (t : count Q 3 = 17) :
    ∃ T a b c, Centre60 Q T a b c ∧
      ((degree Q a,degree Q b,degree Q c,(away Q T).card) ∈ large17 ∨
       ((∀ x, degree Q x ≤ 4) ∧ degree Q a = 4 ∧ degree Q b = 4 ∧ degree Q c = 4 ∧
         (away Q T).card = 7)) := by
  by_cases peak : ∃ p, 5 ≤ degree Q p
  · obtain ⟨T,a,b,c,h,m⟩ := pivot17 lin t peak
    exact ⟨T,a,b,c,h,Or.inl m⟩
  have low (x) : degree Q x ≤ 4 := by by_contra! d; exact peak ⟨x,d⟩
  obtain ⟨T,a,b,c,h⟩ := choose60 lin (by omega)
  refine ⟨T,a,b,c,h,Or.inr ⟨low,?_⟩⟩
  have key := h.classified (by omega) (by omega)
  rw [t] at key
  have := low a
  simp only [allowed60,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at key
  omega

end EFL13M33Three.Outside
