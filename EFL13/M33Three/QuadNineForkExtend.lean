module
public import EFL13.M33Three.QuadNineForkLocal
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}
namespace Setup
variable (B : Setup F L)

open scoped Classical in
noncomputable def allow (x : Point) := univ.filter (fun c => ∃ f, B.valid x f ∧ f 3 = c)
theorem highOnly {c : Fin 13} (m : c ∈ B.opts x i) (h : c ∈ palette) :
    c ∈ B.highs x := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  refine mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _,?_⟩)
  intro v
  obtain ⟨M,n,rfl⟩ := mem_image.mp v
  obtain ⟨g,t⟩ := mem_thru.mp n
  exact (mem_sdiff.mp m).2 (mem_union_right _ (mem_image.mpr
    ⟨M,mem_thru.mpr ⟨out_subset_hp B.S.g (mem_filter.mp g).1,t⟩,by simp [base,combined,g]⟩))

theorem extend (hx : x ∈ outside L) (D : Finset (Fin 13)) (sub : D ⊆ B.opts x 3)
    (someD : D.Nonempty) (cover : B.opts x 3 ⊆ D ∪ B.highs x) :
    ∃ f, B.valid x f ∧ (3 ∈ B.rows x → f 3 ∈ D) := by
  let V := fun i : Fin 4 => if i = 3 then D else B.opts x i
  have same {U : Finset (Fin 4)} (q : 3 ∉ U) :
      U.biUnion (B.opts x) ⊆ U.biUnion V := by
    intro c m
    obtain ⟨i,n,g⟩ := mem_biUnion.mp m
    exact mem_biUnion.mpr ⟨i,n,by simpa only [V,ite_eq_right (show i ≠ 3 from fun e => q (e ▸ n))]⟩
  suffices ∀ U ⊆ B.rows x, U.card ≤ (U.biUnion V).card by
    obtain ⟨f,inj,v⟩ := matchOn (B.rows x) V this
    refine ⟨f,⟨inj,?_⟩,fun h => by simpa [V] using v 3 h⟩
    intro i m
    by_cases q : i = 3
    · subst i
      exact sub (by simpa [V] using v 3 m)
    simpa [V,q] using v i m
  intro U m
  by_cases q : 3 ∈ U
  case neg => exact (B.longHall hx m q).trans (card_le_card (same q))
  have ds : D ⊆ U.biUnion V := fun _ h => mem_biUnion.mpr ⟨3,q,by simpa [V] using h⟩
  by_cases small : U.card ≤ 1
  · exact small.trans (card_pos.mpr (someD.mono ds))
  obtain ⟨i,t⟩ := card_pos.mp (show 0 < (U.erase 3).card by rw [card_erase_of_mem q];omega)
  have incl (j) (n : j ∈ U) (v : j ≠ 3) : B.opts x j ⊆ U.biUnion V :=
    fun _ h => mem_biUnion.mpr ⟨j,n,by simpa [V,v] using h⟩
  have hi := (B.highList x i).trans (incl i (mem_erase.mp t).2 (mem_erase.mp t).1)
  have orig (j) (n : j ∈ U) : B.opts x j ⊆ U.biUnion V := by
    by_cases e : j = 3
    · subst j
      exact cover.trans (union_subset ds hi)
    exact incl j n e
  have le := card_le_card (orig 3 q)
  have b := B.listSize hx 3
  have ub := card_le_card hi
  have hh := B.highsSize x
  have p := card_le_univ U
  rw [Fintype.card_fin] at p
  simp only [↓reduceIte] at b
  by_contra fail
  have allU : U = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin];omega)
  have any (j) : j ∈ U := by rw [allU]; simp
  obtain ⟨j,c,h⟩ := B.lowFour (x := x) (fun j => (mem_filter.mp (m (any j))).2) (by omega)
  have extra := grow hi (B.inPalette x) (orig j (any j) h) (lowOff c)
  omega

end Setup
end EFL13M33Three.QuadNine.Fork
