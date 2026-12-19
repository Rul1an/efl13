module
public import EFL13.M33Three.ReserveClosed
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Reserve
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}
variable {h u v : Fin 13}

def Alone (Q : Family) (T : Line) (h : Fin 13) : Prop :=
  T ∈ tri Q ∧ h ∈ T ∧ ∀ p ∈ T, p ∈ high Q → p = h

theorem score (lin : Linear Q) (sub : S ⊆ tri Q) (crit : Critical S)
    (ht : T ∈ S) (xt : x ∈ T) (yt : y ∈ T) (xy : x ≠ y)
    (top : ∀ p, degree S p ≤ 4) : 5 ≤ degree S x + degree S y := by
  have large := crit.large T ht
  have eq := touch_score lin sub ht
  have yy := mem_erase.mpr ⟨xy.symm,yt⟩
  rw [← add_sum_erase _ _ xt,← add_sum_erase _ _ yy] at eq
  have le := sum_le_sum (s:=(T.erase x).erase y) (fun p _ => top p)
  rw [sum_const,smul_eq_mul,card_erase_of_mem yy,card_erase_of_mem xt,(mem_filter.mp (sub ht)).2] at le
  omega

theorem omitted (lin : Linear Q) (b : Balanced Q) (sub : S ⊆ tri Q)
    (crit : Critical S) (ht : T ∈ tri Q) (xt : x ∈ T) (yt : y ∈ T) (xy : x ≠ y)
    (dx : degree Q x = 2) (dy : degree Q y = 2) :
    T ∉ S ∧ degree S x ≤ 1 ∧ degree S y ≤ 1 := by
  have no : T ∉ S := by
    intro ts
    have := score lin sub crit ts xt yt xy (fun p => (deg_mono sub p).trans (b.upper p))
    have := deg_mono sub x
    have := deg_mono sub y
    omega
  have less (p) (pt : p ∈ T) (d : degree Q p = 2) : degree S p ≤ 1 := by
    have lt : S.filter (p ∈ ·) ⊂ (tri Q).filter (p ∈ ·) :=
      ⟨filter_subset_filter _ sub,fun rev => no (mem_filter.mp (rev (mem_filter.mpr ⟨ht,pt⟩))).1⟩
    rw [degree,tri_sub sub]
    have := card_lt_card lt
    unfold degree at d
    omega
  exact ⟨no,less _ xt dx,less _ yt dy⟩

theorem excludes (lin : Linear Q) (b : Balanced Q) (sub : S ⊆ tri Q)
    (crit : Critical S) (same : high S = high Q) (small : degree S x ≤ 1)
    (hh : h ∈ high Q) (a : Alone Q T h) : x ∉ T := by
  intro xt
  have ts := Plane.retained b sub same a.1 h hh a.2.1
  have xh : x ≠ h := by
    rintro rfl
    rw [← same] at hh
    have := (mem_filter.mp hh).2
    omega
  have bound : ({x,h} : Line).card < T.card := by rw [card_pair xh,(mem_filter.mp a.1).2]; decide
  obtain ⟨p,pt,ne⟩ := exists_mem_notMem_of_card_lt_card bound
  simp only [mem_insert,mem_singleton,not_or] at ne
  have ge := score lin sub crit ts xt pt (Ne.symm ne.1) (fun p => (deg_mono sub p).trans (b.upper p))
  have mh : p ∈ high Q := same ▸ (show p ∈ high S from mem_filter.mpr ⟨mem_univ _,by omega⟩)
  exact ne.2 (a.2.2 p pt mh)

theorem avoid (b : Balanced Q) (dz : degree Q z = 2) :
    ∃ h ∈ high Q, ∀ T, Alone Q T h → z ∉ T := by
  by_contra! no
  choose f hf using no
  let g : ↥(high Q) → ↥(atPt (tri Q) z) := fun i =>
    ⟨f i i.property,mem_filter.mpr ⟨(hf i i.property).1.1,(hf i i.property).2⟩⟩
  have inj : Function.Injective g := by
    intro i j e
    have eq : f i i.property = f j j.property := congrArg Subtype.val e
    apply Subtype.ext
    apply (hf j j.property).1.2.2 _ _ i.property
    rw [← eq]
    exact (hf i i.property).1.2.1
  have lim := Fintype.card_le_of_injective g inj
  rw [Fintype.card_coe,Fintype.card_coe,b.fours] at lim
  change 3 ≤ degree Q z at lim
  omega

theorem two_only (lin : Linear Q) (b : Balanced Q) (hh : h ∈ high Q) :
    ∃ T L, T ≠ L ∧ Alone Q T h ∧ Alone Q L h := by
  have e : ((high Q).erase h).card = 2 := by rw [card_erase_of_mem hh,b.fours]
  obtain ⟨u,v,_,eq⟩ := card_eq_two.mp e
  have hu : h ≠ u := (mem_erase.mp (show u ∈ (high Q).erase h by rw [eq];simp)).1.symm
  have hv : h ≠ v := (mem_erase.mp (show v ∈ (high Q).erase h by rw [eq];simp)).1.symm
  let G := fun p => atPt (tri Q) p
  let W := G h \ (G u ∪ G v)
  have lower : 2 ≤ W.card := by
    have a := card_sdiff_add_card_inter (G h) (G u ∪ G v)
    rw [inter_union_distrib_left] at a
    have c := card_union_le (G h ∩ G u) (G h ∩ G v)
    have d : 4 ≤ (G h).card := (mem_filter.mp hh).2
    have l : (G h ∩ G u).card ≤ 1 := intersection lin hu
    have r : (G h ∩ G v).card ≤ 1 := intersection lin hv
    unfold W; omega
  have one (T) (ht : T ∈ W) : Alone Q T h := by
    obtain ⟨mem,no⟩ := mem_sdiff.mp ht
    obtain ⟨tq,th⟩ := mem_filter.mp mem
    refine ⟨tq,th,?_⟩
    intro p pt hp
    by_contra ne
    have pm := mem_erase.mpr ⟨ne,hp⟩
    rw [eq,mem_insert,mem_singleton] at pm
    rcases pm with rfl|rfl
    · exact no (mem_union_left _ (mem_filter.mpr ⟨tq,pt⟩))
    · exact no (mem_union_right _ (mem_filter.mpr ⟨tq,pt⟩))
  obtain ⟨T,ht⟩ := card_pos.mp (show 0 < W.card by omega)
  obtain ⟨L,hl,no⟩ := exists_mem_notMem_of_card_lt_card (show ({T} : Family).card < W.card by simp; omega)
  exact ⟨T,L,(show L ≠ T by simpa using no).symm,one T ht,one L hl⟩
end EFL13M33Three.Outside.Regular.Reserve
