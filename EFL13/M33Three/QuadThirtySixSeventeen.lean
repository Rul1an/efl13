module
public import EFL13.M33Three.Quad99Row
public import EFL13.M33Three.QuadBalancedRoots
public import EFL13.M33Three.PaschResidues
@[expose] public section

namespace EFLTwoQuadTypes.Actual
open EFL13Geometry EFL13Completion EFL13M33Stars EFL13M33Three EFL13RankSixCatalogue
open ClaudeM36 StarIso CodexTwoQuadClasses Finset TwoAnchors

/-- The extra unit rules out the tied sixteen-triple centre. -/
theorem through_36_seventeen {Q : Family}
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 4) (lin : Linear Q)
    (cov : Covers Q) (lines : Q.card ≤ 36) (two : count Q 4 = 2)
    (away : CoreSol (decoded [15,480]))
    (large : ∀ r ∈ Balanced.high 17, CoreSol (decoded r))
    (small : ∀ r ∈ Balanced.low 17, CoreSol (decoded r)) : Colorable Q := by
  have many : 16 ≤ count Q 3 := by have := two_quad_budget sz cap lin cov two; omega
  obtain ⟨A,ha,B,hb,ne,a,b⟩ := ClaudeM36.two_quads Q two
  have le := lin A ha B hb ne
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp le with d | d
  · have sub : ({A,B} : Family) ⊆ Q := insert_subset ha (singleton_subset_iff.mpr hb)
    have sol : CoreSol {A,B} := by
      apply pair (D := four) (E := quadAway) (a.trans (by decide)) (b.trans (by decide))
        (d.trans (by decide))
      rw [show decoded [15,480] = ({four,quadAway} : Family) by decide +kernel] at away
      exact away
    exact sol Q lin sz sub (long_in_two_quad_core cap two sub (mem_insert_self _ _)
      (mem_insert_of_mem (mem_singleton_self _)) ne a b)

  · obtain ⟨p,hp,score⟩ := Outside.sixteen_centre lin ha hb a b d many
    have pa : p ∉ A := fun h => (mem_compl.mp hp) (mem_union_left _ h)
    have pb : p ∉ B := fun h => (mem_compl.mp hp) (mem_union_right _ h)
    let c := counts (colOf A B p) (starOf Q p)
    have bounds := capacities lin ha hb a b pa pb le
    rw [d] at bounds
    have total : c.oo+c.oa+c.ob+c.oi+c.ab = tdeg Q p :=
      bounds.2.2.2.2
    obtain ⟨oo,ab⟩ := Outside.layer_types lin ha hb a b p hp
    rw [oo,ab] at score
    change 17 + c.oo ≤ 3*(tdeg Q p+c.ab) at score
    have sc : 17 ≤ Balanced.value c := by unfold Balanced.value Sparse.weight; omega
    obtain ⟨r,star,equalities,hs,sol⟩ : ∃ r : List Nat,
        Star (starOf (decoded r) 7) ∧ rootEqualities 15 120 7 r ∧
        signature 15 120 7 r = c ∧ CoreSol (decoded r) := by
      by_cases four : 4 ≤ tdeg Q p
      · obtain ⟨r,hr,hs⟩ := root_intersecting lin ha hb a b pa pb d four
        exact ⟨r,MaskStars.stars1 r hr,⟨StarSignature.first1 r hr,MaskStars.core1 r hr⟩,hs,
          Balanced.high_colour hr (by unfold Balanced.score; rw [hs]; exact sc) large⟩
      · have co : 2*c.oo+c.oa+c.ob+c.oi ≤ 5 := bounds.1
        have ca : c.oa+c.ab ≤ 3 := bounds.2.1
        have cb : c.ob+c.ab ≤ 3 := bounds.2.2.1
        have ci : c.oi ≤ 1 := bounds.2.2.2.1
        have threshold : 2 ≤ Sparse.weight c := by unfold Balanced.value at sc; omega
        obtain ⟨r,hr,hs⟩ := Sparse.member co ca cb ci (by omega) threshold
        obtain ⟨star,eqs⟩ := Sparse.geometry hr
        exact ⟨r,star,eqs,hs,Balanced.low_colour hr (by unfold Balanced.score; rw [hs]; exact sc) small⟩
    obtain ⟨σ,hcol,hstar⟩ := conjugate (col := colOf A B p) (col' := colOf (line 15) (line 120) 7)
      (star_of lin) star
      (fun z => by rw [class_exact a b pa pb le z,classes1 z,d])
      (by rw [types_eq lin ha hb a b,equalities.1]; exact congrArg mkM hs.symm)
    have eq := (transport σ pa pb (by decide) (by decide) hcol hstar).trans equalities.2.symm
    have sub := core_sub sz cap cov two ha hb ne a b pa pb
    exact core_orbit σ eq sol Q lin sz sub (long_in_two_quad_core cap two sub
      (mem_union_left _ (mem_union_left _ (mem_insert_self _ _)))
      (mem_union_left _ (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)))) ne a b)

end EFLTwoQuadTypes.Actual
