module
public import EFL13.M33Three.Quad99Row
public import EFL13.M33Three.QuadSparseAudit
@[expose] public section

namespace EFLTwoQuadTypes.Actual
open EFL13Geometry EFL13Completion EFL13M33Stars EFL13M33Three EFL13RankSixCatalogue
open ClaudeM36 StarIso CodexTwoQuadClasses Finset TwoAnchors

/-- Turn any selected physical exterior centre into a colouring, with the low-degree
colour obligation depending only on the chosen signature predicate. -/
theorem colour_at_exterior {Q : Family} (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (lin : Linear Q) (cov : Covers Q) (two : count Q 4 = 2)
    {A B : Line} (ha : A ∈ Q) (hb : B ∈ Q) (ne : A ≠ B) (a : A.card = 4) (b : B.card = 4)
    (d : (A ∩ B).card = 1) {p : Fin 13} (hp : p ∈ (A ∪ B)ᶜ)
    (wanted : Counts → Prop) (chosen : wanted (counts (colOf A B p) (starOf Q p)))
    (eligible : ∀ c, wanted c → 2 ≤ Sparse.weight c)
    (large : ∀ r ∈ remaining36, CoreSol (decoded r))
    (small : ∀ r ∈ Sparse.roots, wanted (signature 15 120 7 r) → CoreSol (decoded r)) :
    Colorable Q := by
  have le := lin A ha B hb ne
  have pa : p ∉ A := fun h => (mem_compl.mp hp) (mem_union_left _ h)
  have pb : p ∉ B := fun h => (mem_compl.mp hp) (mem_union_right _ h)
  let c := counts (colOf A B p) (starOf Q p)
  have bounds := capacities lin ha hb a b pa pb le
  rw [d] at bounds
  have total : c.oo+c.oa+c.ob+c.oi+c.ab = tdeg Q p :=
    bounds.2.2.2.2
  obtain ⟨r,star,equalities,hs,sol⟩ : ∃ r : List Nat,
      Star (starOf (decoded r) 7) ∧ rootEqualities 15 120 7 r ∧
      signature 15 120 7 r = c ∧ CoreSol (decoded r) := by
    by_cases four : 4 ≤ tdeg Q p
    · obtain ⟨r,hr,hs⟩ := root_intersecting lin ha hb a b pa pb d four
      exact ⟨r,MaskStars.stars1 r hr,⟨StarSignature.first1 r hr,MaskStars.core1 r hr⟩,hs,
        colours61_of_36 large r hr⟩
    · have co : 2*c.oo+c.oa+c.ob+c.oi ≤ 5 := bounds.1
      have ca : c.oa+c.ab ≤ 3 := bounds.2.1
      have cb : c.ob+c.ab ≤ 3 := bounds.2.2.1
      have ci : c.oi ≤ 1 := bounds.2.2.2.1
      obtain ⟨r,hr,hs⟩ := Sparse.member co ca cb ci (by omega) (eligible c chosen)
      obtain ⟨star,eqs⟩ := Sparse.geometry hr
      exact ⟨r,star,eqs,hs,small r hr (hs ▸ chosen)⟩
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
