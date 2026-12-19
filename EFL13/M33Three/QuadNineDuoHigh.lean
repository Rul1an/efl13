module
public import EFL13.M33Three.QuadNineDuoFlex
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork.R
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}
namespace Setup
variable (B : Setup F L)

theorem avail {T : Line} (big : 4 ≤ T.card) (j : Fin 4) (ne : j ≠ 3) :
    ∃ x ∈ T, j ∉ B.bad x := by
  by_contra! h
  obtain ⟨x,m⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨M,k,e⟩ := mem_image.mp (h x m)
  have sub : T ⊆ M := by
    intro y n
    obtain ⟨N,l,d⟩ := mem_image.mp (h y n)
    have eq := B.pin.unique M (mem_thru.mp k).1 N (mem_thru.mp l).1
      (fun z => ne (e.symm.trans z)) (e.trans d.symm)
    exact eq.symm ▸ (mem_thru.mp l).2
  have cap := (card_le_card sub).trans (mem_filter.mp (mem_thru.mp k).1).2.le
  omega

theorem repeated {T : Line} (big : 4 ≤ T.card) (inside : T ⊆ outside L)
    (miss : ∀ x ∈ T, (3 : Fin 4) ∈ B.bad x) :
    ∃ x ∈ T, 2 ≤ deg (outer F L) x := by
  let R := (outer F L).filter (fun M => B.H M ≠ 3)
  have six := Duo.sixPoints B.S (show R ⊆ outer F L from filter_subset _ _) B.pin.count
  by_contra! h
  have sub : R.biUnion id ⊆ outside L \ T := by
    intro x g
    obtain ⟨M,m,t⟩ := mem_biUnion.mp g
    obtain ⟨n,d⟩ := mem_filter.mp m
    refine mem_sdiff.mpr ⟨exteriorSub n t,fun v => ?_⟩
    obtain ⟨N,k,e⟩ := mem_image.mp (miss x v)
    have ne : M ≠ N := fun q => d ((congrArg B.H q).trans e)
    have cap : 1 < (thru (outer F L) x).card :=
      one_lt_card.mpr ⟨M,mem_thru.mpr ⟨n,t⟩,N,k,ne⟩
    exact (not_lt.mpr (show 2 ≤ deg (outer F L) x from cap)) (h x v)
  have bd := card_le_card sub
  rw [card_sdiff_of_subset inside,B.S.nine] at bd
  omega

theorem five {T : Line} (big : 4 ≤ T.card) (inside : T ⊆ outside L)
    {V : Finset (Fin 13)} (cover : ∀ x ∈ T, B.opts x 3 ⊆ V)
    (light : ∃ c ∈ V, c ∉ palette) : 5 ≤ V.card := by
  let A := (univ.erase (3 : Fin 4)).image high
  have sub : A ⊆ V := by
    intro c m
    obtain ⟨j,h,rfl⟩ := mem_image.mp m
    obtain ⟨x,n,f⟩ := B.avail big j (mem_erase.mp h).1
    exact cover x n (B.highList x 3 (mem_image_of_mem high (mem_sdiff.mpr ⟨mem_univ _,f⟩)))
  have cap : A.card = 3 := by
    rw [show A = _ from rfl,card_image_of_injective _ high_inj]
    decide
  have pal : A ⊆ palette := image_subset_image (subset_univ _)
  let D := V \ A
  have sz : D.card + A.card = V.card := card_sdiff_add_card_eq_card sub
  by_contra! small
  have miss (x) (m : x ∈ T) : (3 : Fin 4) ∈ B.bad x := by
    by_contra no
    have inV := cover x m (B.highList x 3 (mem_image_of_mem high (mem_sdiff.mpr ⟨mem_univ _,no⟩)))
    have all : palette ⊆ V := by
      intro c n
      obtain ⟨i,u,rfl⟩ := mem_image.mp n
      by_cases q : i = 3
      · exact q.symm ▸ inV
      exact sub (mem_image_of_mem high (mem_erase.mpr ⟨q,u⟩))
    obtain ⟨c,h,l⟩ := light
    have more := grow all (Subset.refl _) h l
    have four : palette.card = 4 := by
      rw [palette,card_image_of_injective _ high_inj,card_univ,Fintype.card_fin]
    omega
  obtain ⟨x,m,d⟩ := B.repeated big inside miss
  have incl : B.opts x 3 ⊆ B.highs x ∪ D := by
    intro c h
    by_cases q : c ∈ A
    · exact mem_union_left _ (B.highOnly h (pal q))
    exact mem_union_right _ (mem_sdiff.mpr ⟨cover x m h,q⟩)
  have ub := (card_le_card incl).trans (card_union_le _ _)
  have highSize := B.highsSize x
  have lower := B.listSize (inside m) 3
  simp only [↓reduceIte] at lower
  omega

end Setup
end EFL13M33Three.QuadNine.Fork.R
