module
public import EFL13.M33Three.ReciprocalStar
@[expose] public section

namespace EFL13M33Three.Outside.Rest50
open EFL13Geometry Finset
set_option maxHeartbeats 4800000
variable {Q : Family} {H F : Line}

structure Profile (Q : Family) (H F : Line) : Prop where
  size : count Q 3 = 14
  heavy : ∀ p, p ∈ H ↔ 4 ≤ degree Q p
  five : ∀ p, p ∈ F ↔ degree Q p = 5
  high : H.card = 6
  top : F.card = 4
  values : ∀ p, degree Q p = 2 ∨ degree Q p = 4 ∨ degree Q p = 5

def Missing (Q : Family) : Prop := ¬ ∃ T a b c, Centre60 Q T a b c ∧
  (degree Q a,degree Q b,degree Q c,(away Q T).card) ∈
    [(4,4,4,4),(5,4,4,3),(5,5,4,2)]

theorem Profile.sub (p : Profile Q H F) : F ⊆ H := by
  intro x m
  exact (p.heavy x).mpr (by rw [(p.five x).mp m];decide)

theorem Profile.allFive (p : Profile Q H F) (lin : Linear Q) (no : Missing Q)
    {T : Line} (m : T ∈ tri Q) (full : (H ∩ T).card = 3) : (F ∩ T).card = 3 := by
  have ht := (mem_filter.mp m).2
  have e := eq_of_subset_of_card_le (inter_subset_right : H ∩ T ⊆ T) (by omega)
  have incl : T ⊆ H := fun _ h => (mem_inter.mp (e.symm ▸ h : _ ∈ H ∩ T)).1
  obtain ⟨a,b,c,ab,ac,bc,eq,lo,hi⟩ := ordered60 m
  have low := (p.heavy c).mp (incl (by simp [eq]))
  have high : degree Q a ≤ 5 := by have := p.values a; omega
  by_cases fc : degree Q c = 5
  · have s : T ⊆ F := by
      intro x hx
      apply (p.five x).mpr
      simp only [eq,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> omega
    rw [inter_eq_right.mpr s,ht]
  exfalso
  have w : 14 * (60 / degree Q a + 60 / degree Q b + 60 / degree Q c) ≤ 780 := by
    have d (k : ℕ) (u : 4 ≤ k) : 60 / k ≤ 15 := Nat.div_le_div_left u (by decide)
    have := d _ (low.trans (lo.trans hi))
    have := d _ (low.trans lo)
    have := d _ low
    omega
  have tall := hits_exact lin m
  have sum3 : (∑ x ∈ T, degree Q x) = degree Q a + degree Q b + degree Q c := by
    simp [eq,ab,ac,bc,Nat.add_assoc]
  rw [sum3] at tall
  apply no
  refine ⟨T,a,b,c,⟨m,ab,ac,bc,eq,⟨lo,hi⟩,by omega,by omega,by rw [p.size]; exact w,tall⟩,?_⟩
  rw [p.size] at tall
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  omega

private def partners (Q : Family) (H : Line) (x : Fin 13) :=
  ((tri Q).filter (x ∈ ·)).biUnion fun T => (H ∩ T).erase x

private theorem partnerCount (lin : Linear Q) (H : Line) (x : Fin 13) :
    (partners Q H x).card = ∑ T ∈ (tri Q).filter (x ∈ ·), ((H ∩ T).erase x).card := by
  apply card_biUnion
  intro T m U n ne
  obtain ⟨l,xl⟩ := mem_filter.mp m
  obtain ⟨r,xr⟩ := mem_filter.mp n
  exact (punctured_disjoint lin x (mem_filter.mp l).1 (mem_filter.mp r).1 xl xr ne).mono
    (erase_subset_erase _ inter_subset_right) (erase_subset_erase _ inter_subset_right)

private theorem partnerSub (Q : Family) (H : Line) (x : Fin 13) :
    partners Q H x ⊆ H.erase x := by
  intro y m
  obtain ⟨T,_,h⟩ := mem_biUnion.mp m
  exact erase_subset_erase _ inter_subset_left h

private theorem budget (p : Profile Q H F) (lin : Linear Q) :
    (∑ T ∈ tri Q, (H ∩ T).card * (F ∩ T).card) ≤ 40 := by
  have bound (x) (hx : x ∈ F) : (∑ T ∈ (tri Q).filter (x ∈ ·), (H ∩ T).card) ≤ 10 := by
    have sub := card_le_card (partnerSub Q H x)
    rw [partnerCount lin,card_erase_of_mem (p.sub hx),p.high] at sub
    have each (T) (t : T ∈ (tri Q).filter (x ∈ ·)) :
        (H ∩ T).card = ((H ∩ T).erase x).card + 1 :=
      (card_erase_add_one (mem_inter.mpr ⟨p.sub hx,(mem_filter.mp t).2⟩)).symm
    have dx : ((tri Q).filter (x ∈ ·)).card = 5 := (p.five x).mp hx
    rw [sum_congr rfl each,sum_add_distrib,sum_const,smul_eq_mul,dx]
    omega
  have line (T : Line) : (H ∩ T).card * (F ∩ T).card =
      ∑ x ∈ F, if x ∈ T then (H ∩ T).card else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,filter_mem_eq_inter,Nat.mul_comm]
  simp_rw [line]
  rw [sum_comm]
  simp_rw [← sum_filter]
  exact (sum_le_sum bound).trans (by rw [sum_const,smul_eq_mul,p.top])

theorem twoHeavy (p : Profile Q H F) (lin : Linear Q) (no : Missing Q) :
    ∀ T ∈ tri Q, (H ∩ T).card = 2 := by
  have sz : (tri Q).card = 14 := p.size
  have five (x) (m : x ∈ F) := (p.five x).mp m
  have four (x) (m : x ∈ H \ F) : degree Q x = 4 := by
    have := (p.heavy x).mp (mem_sdiff.mp m).1
    have := mt (p.five x).mpr (mem_sdiff.mp m).2
    have := p.values x
    omega
  have df : (∑ T ∈ tri Q, (F ∩ T).card) = 20 := by
    rw [← incidence,sum_congr rfl five,sum_const,smul_eq_mul,p.top]
  have dh : (∑ T ∈ tri Q, (H ∩ T).card) = 28 := by
    rw [← incidence,← sum_sdiff p.sub,sum_congr rfl four,sum_congr rfl five,
      sum_const,sum_const,smul_eq_mul,smul_eq_mul,card_sdiff_of_subset p.sub,p.top,p.high]
  let left (T : Line) := 2 * (H ∩ T).card + 2 * (F ∩ T).card
  let right (T : Line) := 4 + (H ∩ T).card * (F ∩ T).card
  have each (T) (t : T ∈ tri Q) : left T ≤ right T ∧ (left T = right T → (H ∩ T).card = 2) := by
    have cap := (card_le_card (inter_subset_right : H ∩ T ⊆ T)).trans_eq (mem_filter.mp t).2
    have le := card_le_card (inter_subset_inter p.sub (Subset.refl T))
    unfold left right
    rcases (show (H ∩ T).card = 0 ∨ (H ∩ T).card = 1 ∨ (H ∩ T).card = 2 ∨
        (H ∩ T).card = 3 by omega) with z|z|z|z
    · rw [z,zero_mul]; omega
    · rw [z,one_mul]; omega
    · rw [z]; omega
    rw [p.allFive lin no t z,z]
    decide
  intro U u
  by_contra bad
  have lt : (∑ T ∈ tri Q, left T) < ∑ T ∈ tri Q, right T :=
    sum_lt_sum (fun T m => (each T m).1)
      ⟨U,u,lt_of_le_of_ne (each U u).1 (mt (each U u).2 bad)⟩
  unfold left right at lt
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,dh,df,sum_const,smul_eq_mul,sz] at lt
  have := budget p lin
  omega

def edges (H F : Line) : Family := (H.powersetCard 2).erase (H \ F)

def matching (Q : Family) (H : Line) (x : Fin 13) : Family :=
  ((tri Q).filter (x ∈ ·)).image (fun T => H ∩ T)

theorem projectInj (p : Profile Q H F) (lin : Linear Q) (no : Missing Q) :
    Set.InjOn (fun T : Line => H ∩ T) (↑(tri Q) : Set Line) := by
  intro T t U u eq
  by_contra ne
  have sub : H ∩ T ⊆ T ∩ U := subset_inter inter_subset_right
    (by change H ∩ T = H ∩ U at eq; rw [eq]; exact inter_subset_right)
  have bd := (card_le_card sub).trans (lin T (mem_filter.mp t).1 U (mem_filter.mp u).1 ne)
  rw [twoHeavy p lin no T t] at bd
  omega

theorem project (p : Profile Q H F) (lin : Linear Q) (no : Missing Q) :
    (tri Q).image (fun T => H ∩ T) = edges H F := by
  have four : (H \ F).card = 2 := by rw [card_sdiff_of_subset p.sub,p.high,p.top]
  have complete (x) (hx : x ∈ F) : partners Q H x = H.erase x := by
    refine eq_of_subset_of_card_le (partnerSub Q H x) ?_
    have each (T) (t : T ∈ (tri Q).filter (x ∈ ·)) : ((H ∩ T).erase x).card = 1 := by
      obtain ⟨m,h⟩ := mem_filter.mp t
      rw [card_erase_of_mem (mem_inter.mpr ⟨p.sub hx,h⟩),twoHeavy p lin no T m]
    have d : ((tri Q).filter (x ∈ ·)).card = 5 := (p.five x).mp hx
    rw [partnerCount lin,sum_congr rfl each,sum_const,smul_eq_mul,d,
      card_erase_of_mem (p.sub hx),p.high]
  symm
  apply eq_of_subset_of_card_le
  · intro E e
    obtain ⟨ne,k⟩ := mem_erase.mp e
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp k
    have meets : ¬ Disjoint E F := by
      intro dis
      have sub' : E ⊆ H \ F := fun _ h => mem_sdiff.mpr ⟨sub h,disjoint_left.mp dis h⟩
      exact ne (eq_of_subset_of_card_le sub' (by omega))
    obtain ⟨x,xe,xf⟩ := not_disjoint_iff.mp meets
    obtain ⟨y,ey⟩ := card_eq_one.mp (show (E.erase x).card = 1 by rw [card_erase_of_mem xe,sz])
    have ym := mem_erase.mp (show y ∈ E.erase x by rw [ey];simp)
    have yp : y ∈ partners Q H x := by
      rw [complete x xf]
      exact mem_erase.mpr ⟨ym.1,sub ym.2⟩
    obtain ⟨T,t,v⟩ := mem_biUnion.mp yp
    obtain ⟨m,xt⟩ := mem_filter.mp t
    refine mem_image.mpr ⟨T,m,Eq.symm (eq_of_subset_of_card_le ?_ (by rw [twoHeavy p lin no T m,sz]))⟩
    conv_lhs => rw [← insert_erase xe,ey]
    exact insert_subset (mem_inter.mpr ⟨p.sub xf,xt⟩) (singleton_subset_iff.mpr (mem_erase.mp v).2)
  have size : (tri Q).card = 14 := p.size
  have used : H \ F ∈ H.powersetCard 2 := mem_powersetCard.mpr ⟨sdiff_subset,four⟩
  rw [card_image_of_injOn (projectInj p lin no),size,edges,card_erase_of_mem used,
    card_powersetCard,p.high]
  decide

theorem lowCount (p : Profile Q H F) : Hᶜ.card = 7 := by
  rw [card_compl,Fintype.card_fin,p.high]

theorem lowPair (p : Profile Q H F) (lin : Linear Q) (no : Missing Q)
    {x : Fin 13} (hx : x ∈ Hᶜ) :
    (matching Q H x).card = 2 ∧
    (∀ E ∈ matching Q H x, ∀ G ∈ matching Q H x, E ≠ G → Disjoint E G) ∧
    (∀ E ∈ matching Q H x, insert x E ∈ tri Q) := by
  have xt := mem_compl.mp hx
  have join (T) (m : T ∈ tri Q) (h : x ∈ T) : insert x (H ∩ T) = T := by
    refine eq_of_subset_of_card_le (insert_subset h inter_subset_right) ?_
    rw [card_insert_of_notMem (fun v => xt (mem_inter.mp v).1),
      twoHeavy p lin no T m,(mem_filter.mp m).2]
  constructor
  · have inj := projectInj p lin no
    rw [matching,card_image_of_injOn (fun _ u _ v => inj (mem_filter.mp u).1 (mem_filter.mp v).1)]
    change degree Q x = 2
    have := mt (p.heavy x).mpr xt
    have := p.values x
    omega
  constructor
  · intro E e G g ne
    obtain ⟨T,t,rfl⟩ := mem_image.mp e
    obtain ⟨U,u,rfl⟩ := mem_image.mp g
    obtain ⟨mt,tx⟩ := mem_filter.mp t
    obtain ⟨mu,ux⟩ := mem_filter.mp u
    have sub (L : Line) : H ∩ L ⊆ L.erase x := fun y m =>
      mem_erase.mpr ⟨fun h => xt (h ▸ (mem_inter.mp m).1),(mem_inter.mp m).2⟩
    exact (punctured_disjoint lin x (mem_filter.mp mt).1 (mem_filter.mp mu).1 tx ux
      (fun h => ne (by rw [h]))).mono (sub T) (sub U)
  intro E e
  obtain ⟨T,t,rfl⟩ := mem_image.mp e
  obtain ⟨m,tx⟩ := mem_filter.mp t
  rwa [join T m tx]

theorem partition (p : Profile Q H F) (lin : Linear Q) (no : Missing Q) :
    Hᶜ.biUnion (matching Q H) = edges H F ∧
    ∀ x ∈ Hᶜ, ∀ y ∈ Hᶜ, x ≠ y → Disjoint (matching Q H x) (matching Q H y) := by
  have low (T) (m : T ∈ tri Q) : (T \ H).card = 1 := by
    have h := card_sdiff_add_card_inter T H
    rw [inter_comm,twoHeavy p lin no T m,(mem_filter.mp m).2] at h
    omega
  constructor
  · rw [← project p lin no]
    ext E
    constructor
    · intro h
      obtain ⟨x,_,e⟩ := mem_biUnion.mp h
      obtain ⟨T,t,rfl⟩ := mem_image.mp e
      exact mem_image_of_mem _ (mem_filter.mp t).1
    intro h
    obtain ⟨T,t,rfl⟩ := mem_image.mp h
    obtain ⟨x,k⟩ := card_pos.mp (show 0 < (T \ H).card by rw [low T t];decide)
    obtain ⟨xt,xh⟩ := mem_sdiff.mp k
    exact mem_biUnion.mpr ⟨x,mem_compl.mpr xh,
      mem_image_of_mem (fun U : Line => H ∩ U) (mem_filter.mpr ⟨t,xt⟩)⟩
  intro x hx y hy ne
  apply disjoint_left.mpr
  intro E e g
  obtain ⟨T,t,rfl⟩ := mem_image.mp e
  obtain ⟨U,u,eq⟩ := mem_image.mp g
  obtain ⟨mt,tx⟩ := mem_filter.mp t
  obtain ⟨mu,uy⟩ := mem_filter.mp u
  have tu := projectInj p lin no mu mt eq
  subst U
  exact ne (card_le_one.mp (low T mt).le x (mem_sdiff.mpr ⟨tx,mem_compl.mp hx⟩)
    y (mem_sdiff.mpr ⟨uy,mem_compl.mp hy⟩))

end EFL13M33Three.Outside.Rest50
