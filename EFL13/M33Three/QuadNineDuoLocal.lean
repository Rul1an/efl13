module
public import EFL13.M33Three.QuadNineDuoMissing
@[expose] public section
namespace EFL13M33Three.QuadNine.Duo
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}
namespace Setup
variable (B : Setup F L)

theorem extras (all : ∀ i, x ∈ B.gap i) :
    ((B.shades x).erase B.u).image low ⊆ univ.biUnion (B.opts x) := by
  intro c v
  obtain ⟨z,k,rfl⟩ := mem_image.mp v
  obtain ⟨ne,h⟩ := mem_erase.mp k
  obtain ⟨y,m,rfl⟩ := mem_image.mp h
  obtain ⟨s,t,_,free⟩ := B.partner m
  obtain ⟨i,n⟩ := B.oneRow all s t (by simp)
  refine mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
  intro hit
  rcases mem_union.mp hit with a|b
  · obtain ⟨M,w,eq⟩ := mem_image.mp a
    obtain ⟨g,u⟩ := mem_thru.mp w
    unfold base combined at eq
    split at eq
    · exact (by decide +kernel : ∀ i j, high i ≠ low j) _ _ eq
    have d := low_inj eq
    by_cases q : M = L
    · simp only [q,↓reduceIte] at d
      exact ne d.symm
    simp only [q,↓reduceIte] at d
    exact n _ (hitAnchor g q (B.P.anchor i).property u) d
  exact free b

theorem four (all : ∀ i, x ∈ B.gap i) : 4 ≤ (univ.biUnion (B.opts x)).card := by
  let W := ((B.shades x).erase B.u).image low
  have dis : Disjoint W (B.highs x) := by
    refine disjoint_left.mpr fun c m n => ?_
    obtain ⟨z,_,rfl⟩ := mem_image.mp m
    exact lowOff z (image_subset_image (subset_univ _) n)
  have incl : W ∪ B.highs x ⊆ univ.biUnion (B.opts x) :=
    union_subset (B.extras all) (fun _ m => mem_biUnion.mpr ⟨0,mem_univ _,B.highList x 0 m⟩)
  apply le_trans _ (card_le_card incl)
  rw [card_union_of_disjoint dis,show W = _ from rfl,card_image_of_injective _ low_inj]
  have h := B.highsSize x
  have n := pred_card_le_card_erase (s := B.shades x) (a := B.u)
  rw [B.shadeCount] at n
  omega

theorem hall (U : Finset (Fin 4)) (s : ∀ i ∈ U, x ∈ B.gap i) :
    U.card ≤ (U.biUnion (B.opts x)).card := by
  have le (i) (m : i ∈ U) : budget i ≤ (U.biUnion (B.opts x)).card :=
    (B.enough i x (s i m)).trans (card_le_card (show B.opts x i ⊆ U.biUnion (B.opts x)
      from fun _ h => mem_biUnion.mpr ⟨i,m,h⟩))
  by_cases big : 4 ≤ U.card
  · have eq : U = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin];exact big)
    subst U
    rw [card_univ,Fintype.card_fin]
    exact B.four (fun i => s i (mem_univ _))
  by_cases mid : ∃ i ∈ U, 2 ≤ i
  · obtain ⟨i,m,h⟩ := mid
    have q := le i m
    rw [budget,ite_eq_right (not_lt.mpr h)] at q
    omega
  push Not at mid
  have sub : U ⊆ ({0,1} : Finset (Fin 4)) := by
    intro i m
    have := mid i m
    simp only [mem_insert,mem_singleton]; omega
  have ub := (card_le_card sub).trans (show ({0,1} : Finset (Fin 4)).card ≤ 2 by decide)
  rcases U.eq_empty_or_nonempty with rfl|⟨i,m⟩
  · simp
  exact ub.trans (by simpa only [budget,ite_eq_left (mid i m)] using le i m)

theorem solved : B.lists.solved := by
  obtain ⟨x,g⟩ := card_pos.mp (show 0 < (B.gap 0).card by rw [B.gapCard];decide)
  obtain ⟨y,h⟩ := card_pos.mp (show 0 < (B.gap 1).card by rw [B.gapCard];decide)
  by_cases ne : x ≠ y
  · exact B.lists.different g h ne
  have eq := not_not.mp ne
  subst y
  let U := univ.filter (fun i => x ∈ B.gap i)
  obtain ⟨c,inj,v⟩ := Fork.matchOn U (B.opts x)
    (fun V sub => B.hall V (fun _ m => (mem_filter.mp (sub m)).2))
  have inU (i) (m : x ∈ B.gap i) : i ∈ U := mem_filter.mpr ⟨mem_univ _,m⟩
  exact B.lists.together g h c (fun i m => v i (inU i m))
    (fun i j m n => inj (inU i m) (inU j n))
end Setup
end EFL13M33Three.QuadNine.Duo
