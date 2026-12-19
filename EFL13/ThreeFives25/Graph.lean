module
public import EFL13.ShortNine.Kernel
@[expose] public section

namespace EFLThreeFivesM25
open Finset EFL13Geometry

def PairGraph (G : Family) : Prop := ∀ L ∈ G, L.card = 2
def incident (G : Family) (x : Fin 13) : Family := G.filter (x ∈ ·)
def deg (G : Family) (x : Fin 13) : ℕ := (incident G x).card
def around (G : Family) (x : Fin 13) : Line := univ.filter (fun y => y ≠ x ∧ ({x,y} : Line) ∈ G)

private theorem pair_places {L : Line} (two : L.card = 2) {x : Fin 13} (hx : x ∈ L) :
    ∃ y, y ≠ x ∧ L = {x,y} := by
  obtain ⟨y,hy⟩ := card_eq_one.mp (show (L.erase x).card = 1 by rw [card_erase_of_mem hx,two])
  have hy' : y ∈ L.erase x := hy ▸ mem_singleton_self y
  exact ⟨y,ne_of_mem_erase hy',by rw [← insert_erase hx,hy]⟩

private theorem around_spec {G : Family} {x y : Fin 13} :
    y ∈ around G x ↔ y ≠ x ∧ ({x,y} : Line) ∈ G := by
  simp [around]

private theorem around_symm {G : Family} {x y : Fin 13}
    (h : y ∈ around G x) : x ∈ around G y := by
  obtain ⟨ne,hp⟩ := around_spec.mp h
  exact around_spec.mpr ⟨ne.symm,by rwa [pair_comm]⟩

private theorem not_around_self (G : Family) (x : Fin 13) : x ∉ around G x := by
  simp [around]

theorem card_around {G : Family} (gp : PairGraph G) (x : Fin 13) :
    (around G x).card = deg G x := by
  let f (y : Fin 13) : Line := {x,y}
  have eq : (around G x).image f = incident G x := by
    ext L
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨(around_spec.mp hy).2,by simp [f]⟩
    · intro h
      obtain ⟨lg,lx⟩ := mem_filter.mp h
      obtain ⟨y,no,rfl⟩ := pair_places (gp L lg) lx
      exact mem_image.mpr ⟨y,around_spec.mpr ⟨no,lg⟩,rfl⟩
  have inj : Set.InjOn f (around G x : Set (Fin 13)) := by
    intro y hy z hz h
    have my : y ∈ f z := by rw [← h]; simp [f]
    simp only [f,mem_insert,mem_singleton] at my
    exact my.resolve_left (around_spec.mp hy).1
  rw [deg,← eq,card_image_of_injOn inj]

private theorem degrees_sum {G : Family} (gp : PairGraph G) :
    (∑ x : Fin 13, deg G x) = 2 * G.card := by
  have e := EFLShortQuadNine.double_count G (fun _ => 1)
  have every (L : Line) (hl : L ∈ G) : (∑ _x ∈ L, 1) = 2 := by simpa using gp L hl
  rw [sum_congr rfl every,sum_const,nsmul_eq_mul,Nat.cast_id] at e
  simpa [deg,incident,EFLShortQuadNine.star,mul_comm] using e

private theorem sum_near {G : Family} (gp : PairGraph G) (x : Fin 13) :
    deg G x + ∑ y ∈ around G x, deg G y ≤ 2 * G.card := by
  have b := sum_le_sum_of_subset (subset_univ (insert x (around G x))) (f := deg G)
  rwa [sum_insert (not_around_self G x),degrees_sum gp] at b

theorem upper_six {G : Family} (gp : PairGraph G) (small : G.card ≤ 9)
    (even : ∀ x, deg G x % 2 = 0) : ∀ x, deg G x ≤ 6 := by
  intro x
  have each (y : Fin 13) (hy : y ∈ around G x) : 2 ≤ deg G y := by
    have pop : 0 < (incident G y).card :=
      card_pos.mpr ⟨{x,y},mem_filter.mpr ⟨(around_spec.mp hy).2,by simp⟩⟩
    change 0 < deg G y at pop
    have := even y
    omega
  have lo := sum_le_sum each
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_around gp] at lo
  have bound := sum_near gp x
  omega

theorem light_edge {G : Family} (gp : PairGraph G) (small : G.card ≤ 9)
    (six : ∀ x, deg G x ≤ 6) (ne : G.Nonempty) :
    ∃ x y : Fin 13, x ≠ y ∧ ({x,y} : Line) ∈ G ∧ deg G x + deg G y ≤ 7 := by
  classical
  by_contra! no
  obtain ⟨x,_,largest⟩ := exists_max_image (univ : Line) (deg G) univ_nonempty
  have mx (y : Fin 13) : deg G y ≤ deg G x := largest y (mem_univ _)
  let N := around G x
  have cate : N.card = deg G x := card_around gp x
  have xnot : x ∉ N := not_around_self G x
  have atLeast4 : 4 ≤ deg G x := by
    obtain ⟨L,hL⟩ := ne
    obtain ⟨a,b,eq,rfl⟩ := card_eq_two.mp (gp L hL)
    have h := no a b eq hL
    have ha := mx a
    have hb := mx b
    omega
  have lower (y : Fin 13) (hy : y ∈ N) : 8 - deg G x ≤ deg G y := by
    obtain ⟨different,hp⟩ := around_spec.mp hy
    have := no x y different.symm hp
    omega
  have sum := sum_near gp x
  change deg G x + ∑ y ∈ N, deg G y ≤ 2 * G.card at sum
  have sixx : deg G x = 6 := by
    have lo := sum_le_sum lower
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,cate] at lo
    have cap := six x
    interval_cases deg G x <;> simp_all <;> omega
  have two_each (y : Fin 13) (hy : y ∈ N) : 2 ≤ deg G y := by
    have := lower y hy
    omega
  have two_exact (y : Fin 13) (hy : y ∈ N) : deg G y = 2 := by
    have lo : ∑ _z ∈ N.erase y, 2 ≤ ∑ z ∈ N.erase y, deg G z :=
      sum_le_sum (fun z hz => two_each z (mem_of_mem_erase hz))
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem hy,cate,sixx] at lo
    have ex := sum_erase_add N (deg G) hy
    have := two_each y hy
    omega
  have zero_outside (z : Fin 13) (hzx : z ≠ x) (hzn : z ∉ N) : deg G z = 0 := by
    have lo : ∑ _y ∈ N, 2 ≤ ∑ y ∈ N, deg G y := sum_le_sum two_each
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,cate,sixx] at lo
    have zn : z ∉ insert x N := by simp [hzx,hzn]
    have b := sum_le_sum_of_subset (subset_univ (insert z (insert x N))) (f := deg G)
    rw [sum_insert zn,sum_insert xnot,degrees_sum gp] at b
    omega
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < N.card)
  have dy := two_exact y hy
  have xy : x ∈ around G y := around_symm hy
  have cd := card_around gp y
  have rest : ((around G y).erase x).card = 1 := by rw [card_erase_of_mem xy,cd,dy]
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < ((around G y).erase x).card)
  obtain ⟨zx,hz'⟩ := mem_erase.mp hz
  obtain ⟨zy,l⟩ := around_spec.mp hz'
  have zp : 0 < deg G z := by
    rw [← card_around gp z]
    exact card_pos.mpr ⟨y,around_symm hz'⟩
  have zn : z ∈ N := by
    by_contra h
    have := zero_outside z zx h
    omega
  have dz := two_exact z zn
  have := no y z zy.symm l
  omega

end EFLThreeFivesM25
