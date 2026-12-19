module
public import EFL13.M33Three.SingleSpread
public import EFL13.M33Three.CoreRepaint
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Single
open EFL13Geometry EFL13Completion EFLFan Finset
variable {Q S : Family} {x y : Fin 13} {c : Line → Fin 6}

theorem rich (t : count Q 3 = 13) (dx : degree Q x = 1)
    (rest : ∀ p, p ≠ x → 3 ≤ degree Q p) (c : Line → Fin 6)
    {Y : Line} (ten : Y.card = 10) :
    3 ≤ (Y.filter fun y => 2 ≤ (choices Q x c y).card).card := by
  have total : ∑ p : Fin 13, degree Q p = 39 := by
    rw [incidence]
    simp only [univ_inter]
    have three (T : Line) (ht : T ∈ tri Q) : T.card = 3 := (mem_filter.mp ht).2
    change (tri Q).card = 13 at t
    rw [sum_congr rfl three,sum_const,smul_eq_mul,t]
  let B := univ.filter (fun y => 4 ≤ degree Q y)
  have bound (p : Fin 13) (_ : p ∈ univ) :
      3 + (if 4 ≤ degree Q p then 1 else 0) ≤ degree Q p + (if p = x then 2 else 0) := by
    by_cases px : p = x
    · simp [px,dx]
    have := rest p px
    split_ifs <;> omega
  have small := sum_le_sum bound
  rw [sum_add_distrib,sum_add_distrib,total,← card_filter,sum_const,smul_eq_mul,card_univ,
    Fintype.card_fin,sum_ite_eq',ite_eq_left (mem_univ x)] at small
  have le : B.card ≤ 2 := by unfold B; omega
  have inc : Y \ B ⊆ Y.filter (fun y => 2 ≤ (choices Q x c y).card) := by
    intro y hy
    obtain ⟨yy,out⟩ := mem_sdiff.mp hy
    have low : ¬4 ≤ degree Q y := fun big => out (mem_filter.mpr ⟨mem_univ _,big⟩)
    have one : (EFLFan.used (tri Q) c x).card ≤ 1 := card_image_le.trans dx.le
    have two : (EFLFan.used (tri Q) c y).card ≤ degree Q y := card_image_le
    have := card_union_le (EFLFan.used (tri Q) c x) (EFLFan.used (tri Q) c y)
    refine mem_filter.mpr ⟨yy,?_⟩
    rw [choices,card_compl,Fintype.card_fin]
    omega
  have := card_le_card inc
  have := card_sdiff_add_card_inter Y B
  have := card_le_card (inter_subset_right (s₁:=Y) (s₂:=B))
  omega

def Available (S : Family) (c : Line → Fin 6) (L : Line) (i : Fin 6) :=
  ∀ T ∈ S, (L ∩ T).Nonempty → c T ≠ i

theorem available {i : Fin 6} (opt : i ∈ choices Q x c y) :
    Available (tri Q) c {x,y} i := by
  intro T ht hit eq
  obtain ⟨p,hp⟩ := hit
  obtain ⟨pm,pt⟩ := mem_inter.mp hp
  apply mem_compl.mp opt
  simp only [mem_insert,mem_singleton] at pm
  rcases pm with rfl|rfl
  · exact mem_union_left _ (mem_image.mpr ⟨T,mem_filter.mpr ⟨ht,pt⟩,eq⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨T,mem_filter.mpr ⟨ht,pt⟩,eq⟩)

theorem paint_add {L : Line} {i : Fin 6} (ok : Paint S c) (a : Available S c L i) :
    Paint (insert L S) (changeAt c L i) := by
  apply put_back
  · apply paint_sub _ ok
    intro T ht
    obtain ⟨ne,inside⟩ := mem_erase.mp ht
    exact (mem_insert.mp inside).resolve_left ne
  intro hit
  obtain ⟨T,ht,eq⟩ := mem_image.mp hit
  obtain ⟨ne,inside⟩ := adjacent_data ht
  exact a T ((mem_insert.mp inside).resolve_left ne) (mem_filter.mp ht).2 eq

theorem Available.next {L M : Line} {i j : Fin 6} (a : Available S c L i) (ne : j ≠ i) :
    Available (insert M S) (changeAt c M j) L i := by
  intro T ht hit
  by_cases tm : T = M
  · simp [changeAt,tm,ne]
  simpa [changeAt,tm] using a T ((mem_insert.mp ht).resolve_left tm) hit

theorem three (ok : Paint S c) {L M N : Line} {i j k : Fin 6}
    (a : Available S c L i) (b : Available S c M j) (d : Available S c N k)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Six (insert N (insert M (insert L S))) :=
  ⟨_,paint_add (paint_add (paint_add ok a) (b.next ij)) ((d.next ik).next jk)⟩

end EFL13M33Three.Outside.Regular.Single
