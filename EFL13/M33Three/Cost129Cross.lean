module
public import EFL13.M33Three.Cost129Fork
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost129
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

variable {S C D : Line} {G : Family}
theorem fifth (f : Fork S G x A B) (size : S.card = 5) : ∃ t, S = insert t (A ∪ B) := by
  have sub := union_subset f.inside f.other
  have four : (A ∪ B).card = 4 := by
    rw [card_union_of_disjoint (disjoint_left.mpr (fun {_} => f.apart _)),f.first,f.second]
  obtain ⟨t,eq⟩ := card_eq_one.mp (show (S \ (A ∪ B)).card = 1 by rw [card_sdiff_of_subset sub,size,four])
  exact ⟨t,by rw [← singleton_union,← eq,sdiff_union_of_subset sub]⟩

theorem nonrepeat (d : Data Q) (hx : x ∈ low Q 2) (ne : x ≠ y)
    (f : Fork (low Q 4) (tri Q) x A B) (g : Fork (low Q 4) (tri Q) y C D) :
    C ≠ A := by
  rintro rfl
  have ax : insert x C ∈ atPt (tri Q) x := by rw [f.exactStar]; simp
  have ay : insert y C ∈ atPt (tri Q) y := by rw [g.exactStar]; simp
  have neq : insert x C ≠ insert y C := by
    intro eq
    have m : x ∈ insert y C := eq ▸ mem_insert_self _ _
    have := (mem_filter.mp (g.inside ((mem_insert.mp m).resolve_left ne))).2
    have := (mem_filter.mp hx).2
    omega
  have le := d.lin _ (mem_filter.mp (mem_filter.mp ax).1).1 _ (mem_filter.mp (mem_filter.mp ay).1).1 neq
  have sub : C ⊆ insert x C ∩ insert y C := subset_inter (subset_insert _ _) (subset_insert _ _)
  have := (card_le_card sub).trans le
  have := g.first
  omega

theorem choose_cross (f : Fork S G x A B) (g : Fork S G y C D)
    (sz : S.card = 5) :
    ∃ U V, Fork S G y U V ∧ U ⊆ A ∪ B := by
  obtain ⟨t,eq⟩ := fifth f sz
  by_cases tc : t ∈ C
  · refine ⟨D,C,g.swap,?_⟩
    intro v hv
    have m := g.other hv
    rw [eq,mem_insert] at m
    exact m.resolve_left (by rintro rfl; exact g.apart _ tc hv)
  refine ⟨C,D,g,?_⟩
  intro v hv
  have m := g.inside hv
  rw [eq,mem_insert] at m
  exact m.resolve_left (by rintro rfl; contradiction)

theorem orient (f : Fork S G x A B) (g : Fork S G y C D) (sub : C ⊆ A ∪ B)
    (ca : C ≠ A) (cb : C ≠ B) :
    ∃ a b c r, A = {a,b} ∧ B = {c,r} ∧ C = {a,c} := by
  have hit {P R : Line} (u : C ⊆ P ∪ R) (n : C ≠ R) (r : R.card = 2) :
      ∃ v ∈ C, v ∈ P := by
    by_contra! no
    apply n
    exact eq_of_subset_of_card_le (fun w hw => (mem_union.mp (u hw)).resolve_left (no w hw))
      (by rw [r,g.first])
  obtain ⟨a,ac,aa⟩ := hit sub cb f.second
  obtain ⟨c,cc,cb'⟩ := hit (show C ⊆ B ∪ A by rwa [union_comm]) ca f.first
  have ne : a ≠ c := by rintro rfl; exact f.apart _ aa cb'
  obtain ⟨b,be⟩ := card_eq_one.mp (show (A.erase a).card = 1 by rw [card_erase_of_mem aa,f.first])
  obtain ⟨r,re⟩ := card_eq_one.mp (show (B.erase c).card = 1 by rw [card_erase_of_mem cb',f.second])
  refine ⟨a,b,c,r,by rw [← be,insert_erase aa],by rw [← re,insert_erase cb'],?_⟩
  exact (eq_of_subset_of_card_le (insert_subset ac (singleton_subset_iff.mpr cc))
    (by rw [g.first,card_pair ne])).symm
end EFL13M33Three.Outside.Regular.Cost129
