module
public import EFL13.M33Three.Quad99Bases
@[expose] public section
namespace EFL13M33Three.TwoAnchors
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars EFLTwoQuadTypes Finset

/-- When Q has exactly two quads, every long line belongs to a core containing both. -/
theorem long_in_two_quad_core {Q S : Family} {A B : Line}
    (cap : ∀ L ∈ Q, L.card ≤ 4) (two : count Q 4 = 2)
    (sub : S ⊆ Q) (ha : A ∈ S) (hb : B ∈ S) (ne : A ≠ B) (a : A.card = 4) (b : B.card = 4) :
    ∀ L ∈ Q, 4 ≤ L.card → L ∈ S := by
  let quads := Q.filter (fun L => L.card = 4)
  have incl : ({A,B} : Family) ⊆ quads :=
    insert_subset (mem_filter.mpr ⟨sub ha,a⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨sub hb,b⟩))
  have all : ({A,B} : Family) = quads := eq_of_subset_of_card_le incl (by
    change count Q 4 ≤ _
    rw [two,card_pair ne])
  intro L hl big
  have q : L ∈ quads := mem_filter.mpr ⟨hl,le_antisymm (cap L hl) big⟩
  rw [← all] at q
  exact (insert_subset ha (singleton_subset_iff.mpr hb)) q

/-- The colour proof needs one base for the 38 disjoint cases plus the intersecting roots. -/
theorem colour_from_root99 {Q S : Family} {A B : Line}
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q) (cap : ∀ L ∈ Q, L.card ≤ 4)
    (two : count Q 4 = 2) (sub : S ⊆ Q) (ha : A ∈ S) (hb : B ∈ S)
    (ne : A ≠ B) (a : A.card = 4) (b : B.card = 4)
    (cover : ∃ r ∈ roots0 ++ roots1, ∃ e : Equiv.Perm (Fin 13), permFamily e S = decoded r)
    (away : CoreSol (decoded [15,480])) (touch : ∀ r ∈ roots1, CoreSol (decoded r)) :
    Colorable Q := by
  obtain ⟨r,hr,e,eq⟩ := cover
  have sol : CoreSol (decoded r) := (List.mem_append.mp hr).elim
    (roots38_from_disjoint away r) (touch r)
  exact core_orbit e eq sol Q lin sz sub (long_in_two_quad_core cap two sub ha hb ne a b)

end EFL13M33Three.TwoAnchors
