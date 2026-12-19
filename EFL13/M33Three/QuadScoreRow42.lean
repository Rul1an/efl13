module
public import EFL13.M33Three.QuadLineRows
public import EFL13.M33Three.QuadScoreSmall
public import EFL13.M33Three.QuadScoreHigh
@[expose] public section

namespace EFLTwoQuadTypes.Actual
open EFL13Geometry EFL13Completion EFL13M33Stars EFL13M33Three EFL13RankSixCatalogue
open ClaudeM36 StarIso CodexTwoQuadClasses Finset TwoAnchors

private theorem contain_long {Q S : Family} {A B : Line}
    (cap : ∀ L ∈ Q, L.card ≤ 4) (two : count Q 4 = 2)
    (sub : S ⊆ Q) (ha : A ∈ S) (hb : B ∈ S) (ne : A ≠ B) (a : A.card = 4) (b : B.card = 4) :
    ∀ L ∈ Q, 4 ≤ L.card → L ∈ S := by
  have ab : ({A,B} : Family) ⊆ S := insert_subset ha (singleton_subset_iff.mpr hb)
  have incl : ({A,B} : Family) ⊆ Q.filter (·.card = 4) :=
    insert_subset (mem_filter.mpr ⟨sub ha,a⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨sub hb,b⟩))
  have eq := eq_of_subset_of_card_le incl (by rw [card_pair ne]; exact two.le)
  intro L hL big
  exact ab (eq ▸ (mem_filter.mpr ⟨hL,le_antisymm (cap L hL) big⟩ : L ∈ Q.filter (·.card = 4)))


theorem score_rows {Q : Family} (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (lin : Linear Q) (cov : Covers Q)
    (many : 13 ≤ count Q 3) (two : count Q 4 = 2)
    (away : CoreSol (decoded [15,480]))
    (large : ∀ r ∈ Score.largeColours, CoreSol (decoded r))
    (small : ∀ r ∈ Score.smallColours, CoreSol (decoded r)) : Colorable Q := by
  obtain ⟨A,ha,B,hb,ne,a,b⟩ := ClaudeM36.two_quads Q two
  have le := lin A ha B hb ne
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp le with d | d
  · have sub : ({A,B} : Family) ⊆ Q := insert_subset ha (singleton_subset_iff.mpr hb)
    have sol : CoreSol {A,B} := by
      apply pair (D := four) (E := quadAway) (a.trans (by decide)) (b.trans (by decide))
        (d.trans (by decide))
      rw [show decoded [15,480] = ({four,quadAway} : Family) by decide +kernel] at away
      exact away
    exact sol Q lin sz sub (contain_long cap two sub (mem_insert_self _ _)
      (mem_insert_of_mem (mem_singleton_self _)) ne a b)

  · obtain ⟨p,hp,score⟩ := Outside.score_centre lin ha hb a b d many
    have pa : p ∉ A := fun h => (mem_compl.mp hp) (mem_union_left _ h)
    have pb : p ∉ B := fun h => (mem_compl.mp hp) (mem_union_right _ h)
    let c := counts (colOf A B p) (starOf Q p)
    have total : c.oo+c.oa+c.ob+c.oi+c.ab = tdeg Q p :=
      (capacities lin ha hb a b pa pb le).2.2.2.2
    rw [(Outside.layer_types lin ha hb a b p hp).2] at score
    change 5 ≤ tdeg Q p + c.ab at score
    have sc : 5 ≤ c.oo+c.oa+c.ob+c.oi+c.ab+c.ab := by omega
    obtain ⟨r,star,equalities,hs,sol⟩ : ∃ r : List Nat,
        Star (starOf (decoded r) 7) ∧ rootEqualities 15 120 7 r ∧
        signature 15 120 7 r = c ∧ CoreSol (decoded r) := by
      by_cases four : 4 ≤ tdeg Q p
      · obtain ⟨r,hr,hs⟩ := root_intersecting lin ha hb a b pa pb d four
        exact ⟨r,MaskStars.stars1 r hr,⟨StarSignature.first1 r hr,MaskStars.core1 r hr⟩,hs,
          Score.large_colour hr (by rw [hs]; exact decide_eq_true sc) large⟩
      · obtain ⟨r,hr,hs⟩ := Score.small_keys (c := c) (by omega) sc
        obtain ⟨star,eqs⟩ := Score.small_geometry hr
        exact ⟨r,star,eqs,hs,Score.small_colour hr small⟩
    obtain ⟨σ,hcol,hstar⟩ := conjugate (col := colOf A B p) (col' := colOf (line 15) (line 120) 7)
      (star_of lin) star
      (fun z => by rw [class_exact a b pa pb le z,classes1 z,d])
      (by rw [types_eq lin ha hb a b,equalities.1]; exact congrArg mkM hs.symm)
    have eq := (transport σ pa pb (by decide) (by decide) hcol hstar).trans equalities.2.symm
    have sub := core_sub sz cap cov two ha hb ne a b pa pb
    exact core_orbit σ eq sol Q lin sz sub (contain_long cap two sub
      (mem_union_left _ (mem_union_left _ (mem_insert_self _ _)))
      (mem_union_left _ (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)))) ne a b)


theorem score_row42 {Q : Family} (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (lin : Linear Q) (cov : Covers Q)
    (lines : Q.card = 42) (two : count Q 4 = 2)
    (away : CoreSol (decoded [15,480])) (large : ∀ r ∈ Score.largeColours, CoreSol (decoded r))
    (small : ∀ r ∈ Score.smallColours, CoreSol (decoded r)) : Colorable Q :=
  score_rows sz cap lin cov (by have := two_quad_budget sz cap lin cov two; omega) two away large small

end EFLTwoQuadTypes.Actual
