module
public import EFL13.M33Three.Quad99Row
public import EFL13.M33Three.QuadSparseAudit
public import EFL13.M33Three.QuadSaturatedScore
@[expose] public section

namespace EFLTwoQuadTypes.FortyFour
open EFL13M33Three EFL13M33Stars EFLPairDerivation ClaudeM36 StarIso Sparse

def wanted (c : Counts) : Bool := decide (5 ≤ Sparse.weight c ∨
    (3 ≤ c.oo+c.oa+c.ob+c.oi+c.ab ∧ Sparse.weight c = 4 ∧ c.oo = 0))
def boundaryTargets := representatives.filter (fun r => wanted (signature 15 120 7 r))
def highTargets := Score.extra ++ colourTargets false
theorem sizes : boundaryTargets.length = 7 ∧ highTargets.length = 32 ∧ highTargets.Nodup := by decide +kernel

private theorem score_subset : Score.largeColours.all highTargets.contains = true := by decide +kernel
theorem high_colour {r} (hr : r ∈ roots1) (w : wanted (signature 15 120 7 r) = true)
    (col : ∀ t ∈ highTargets, CoreSol (decoded t)) : CoreSol (decoded r) := by
  let c := signature 15 120 7 r
  change wanted c = true at w
  rcases of_decide_eq_true w with hi | ⟨_,_,oo⟩
  · apply Score.large_colour hr (decide_eq_true hi)
    exact fun t ht => col t (List.contains_iff_mem.mp (List.all_eq_true.mp score_subset t ht))
  · apply weighted_root_colour (b := false) hr _ (fun t ht => col t (List.mem_append_right _ ht))
    change (_ || decide (c.oo ≤ c.ab)) = true
    exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true (by omega)))

private theorem maps : Sparse.roots.all (fun r => !wanted (signature 15 120 7 r) ||
    boundaryTargets.contains r || swaps.any (fun m => r == m.1 &&
      boundaryTargets.contains m.2.1 && moved m.2.2 r m.2.1)) = true := by decide +kernel

theorem boundary_colour {r} (hr : r ∈ Sparse.roots) (w : wanted (signature 15 120 7 r) = true)
    (col : ∀ s ∈ boundaryTargets, CoreSol (decoded s)) : CoreSol (decoded r) := by
  have t := List.all_eq_true.mp maps r hr
  simp only [w,Bool.not_true,Bool.false_or,Bool.or_eq_true] at t
  rcases t with direct | via
  · exact col _ (List.contains_iff_mem.mp direct)
  · obtain ⟨m,_,ok⟩ := List.any_eq_true.mp via
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    apply colour_of_mask_permutation ok.2
    exact col _ (List.contains_iff_mem.mp ok.1.2)
end EFLTwoQuadTypes.FortyFour

namespace EFLTwoQuadTypes.Actual
open EFL13Geometry EFL13Completion EFL13M33Stars EFL13M33Three EFL13RankSixCatalogue
open ClaudeM36 StarIso CodexTwoQuadClasses Finset TwoAnchors

theorem through_44_boundary {Q : Family} (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (lin : Linear Q) (cov : Covers Q)
    (lines : Q.card ≤ 44) (two : count Q 4 = 2)
    (away : CoreSol (decoded [15,480])) (large : ∀ r ∈ FortyFour.highTargets, CoreSol (decoded r))
    (small : ∀ r ∈ FortyFour.boundaryTargets, CoreSol (decoded r)) : Colorable Q := by
  have many : 12 ≤ count Q 3 := by have := two_quad_budget sz cap lin cov two; omega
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

  · obtain ⟨p,hp,select⟩ := Outside.twelve_centre lin ha hb a b d many
    have pa : p ∉ A := fun h => (mem_compl.mp hp) (mem_union_left _ h)
    have pb : p ∉ B := fun h => (mem_compl.mp hp) (mem_union_right _ h)
    let c := counts (colOf A B p) (starOf Q p)
    have bounds := capacities lin ha hb a b pa pb le
    rw [d] at bounds
    have total : c.oo+c.oa+c.ob+c.oi+c.ab = tdeg Q p :=
      bounds.2.2.2.2
    obtain ⟨oo,ab⟩ := Outside.layer_types lin ha hb a b p hp
    rw [oo,ab] at select
    change 5 ≤ tdeg Q p+c.ab ∨ (3 ≤ tdeg Q p ∧ tdeg Q p+c.ab=4 ∧ c.oo=0) at select
    have w : FortyFour.wanted c = true := by
      apply decide_eq_true
      change 5 ≤ c.oo+c.oa+c.ob+c.oi+c.ab+c.ab ∨
        (3 ≤ c.oo+c.oa+c.ob+c.oi+c.ab ∧ c.oo+c.oa+c.ob+c.oi+c.ab+c.ab=4 ∧ c.oo=0)
      omega
    have threshold : 2 ≤ Sparse.weight c := by unfold Sparse.weight; omega
    obtain ⟨r,star,equalities,hs,sol⟩ : ∃ r : List Nat,
        Star (starOf (decoded r) 7) ∧ rootEqualities 15 120 7 r ∧
        signature 15 120 7 r = c ∧ CoreSol (decoded r) := by
      by_cases four : 4 ≤ tdeg Q p
      · obtain ⟨r,hr,hs⟩ := root_intersecting lin ha hb a b pa pb d four
        exact ⟨r,MaskStars.stars1 r hr,⟨StarSignature.first1 r hr,MaskStars.core1 r hr⟩,hs,
          FortyFour.high_colour hr (hs ▸ w) large⟩
      · have co : 2*c.oo+c.oa+c.ob+c.oi ≤ 5 := bounds.1
        have ca : c.oa+c.ab ≤ 3 := bounds.2.1
        have cb : c.ob+c.ab ≤ 3 := bounds.2.2.1
        have ci : c.oi ≤ 1 := bounds.2.2.2.1
        obtain ⟨r,hr,hs⟩ := Sparse.member co ca cb ci (by omega) threshold
        obtain ⟨star,eqs⟩ := Sparse.geometry hr
        exact ⟨r,star,eqs,hs,FortyFour.boundary_colour hr (hs ▸ w) small⟩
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
