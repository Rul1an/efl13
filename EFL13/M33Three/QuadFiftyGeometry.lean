module
public import EFL13.M33Three.QuadSelectedExterior
public import EFL13.M33Three.QuadSaturatedScore
@[expose] public section

namespace EFLTwoQuadTypes.Fifty
open EFLTwoQuadTypes.Sparse
open EFL13M33Three EFL13M33Stars EFLPairDerivation ClaudeM36 StarIso

def wanted (c : Counts) : Bool := decide (4 ≤ weight c ∨
    (3 ≤ c.oa+c.ob+c.oi ∧ c.oo = 0 ∧ c.ab = 0))
def boundaryTargets := representatives.filter (fun r => wanted (signature 15 120 7 r))
theorem boundary_sizes : boundaryTargets.length = 15 ∧ boundaryTargets.Nodup := by decide +kernel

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
end EFLTwoQuadTypes.Fifty

namespace EFLTwoQuadTypes.Actual
open EFL13Geometry EFL13Completion EFL13M33Stars EFL13M33Three EFL13RankSixCatalogue
open ClaudeM36 StarIso CodexTwoQuadClasses Finset TwoAnchors Outside

theorem through_50_of_exception {Q : Family} (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (lin : Linear Q) (cov : Covers Q)
    (lines : Q.card ≤ 50) (two : count Q 4 = 2)
    (exception : ∀ {F : Family}, Linear F → (∀ L ∈ F, 2 ≤ L.card) →
      (∀ L ∈ F, L.card ≤ 4) → count F 4 = 2 →
      ∀ {A B : Line}, A ∈ F → B ∈ F → A.card = 4 → B.card = 4 →
      (A ∩ B).card = 1 → 9 ≤ count F 3 →
      (∀ p ∈ (A ∪ B)ᶜ, degree F p + hits (layer F (A ∪ B)ᶜ 1) p ≤ 3) →
      (∀ p ∈ (A ∪ B)ᶜ, degree F p ≤ 2) → Colorable F)
    (away : CoreSol (decoded [15,480])) (large : ∀ r ∈ remaining36, CoreSol (decoded r))
    (small : ∀ r ∈ Fifty.boundaryTargets, CoreSol (decoded r)) : Colorable Q := by
  have many : 9 ≤ count Q 3 := by have := two_quad_budget sz cap lin cov two; omega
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

  · have choose : Colorable Q ∨ ∃ p ∈ (A ∪ B)ᶜ,
        Fifty.wanted (counts (colOf A B p) (starOf Q p)) = true := by
      by_cases high : ∃ p ∈ (A ∪ B)ᶜ, 4 ≤ Outside.degree Q p + Outside.hits (Outside.layer Q (A ∪ B)ᶜ 1) p
      · obtain ⟨p,hp,score⟩ := high
        refine Or.inr ⟨p,hp,decide_eq_true (Or.inl ?_)⟩
        have pa : p ∉ A := fun h => (mem_compl.mp hp) (mem_union_left _ h)
        have pb : p ∉ B := fun h => (mem_compl.mp hp) (mem_union_right _ h)
        let c := counts (colOf A B p) (starOf Q p)
        have total : c.oo+c.oa+c.ob+c.oi+c.ab = tdeg Q p := (capacities lin ha hb a b pa pb le).2.2.2.2
        rw [(Outside.layer_types lin ha hb a b p hp).2] at score
        change 4 ≤ tdeg Q p + c.ab at score
        change 4 ≤ c.oo+c.oa+c.ob+c.oi+c.ab+c.ab
        omega
      · push Not at high
        have low : ∀ x ∈ (A ∪ B)ᶜ, Outside.degree Q x + Outside.hits (Outside.layer Q (A ∪ B)ᶜ 1) x ≤ 3 :=
          fun x hx => Nat.le_of_lt_succ (high x hx)
        obtain ⟨_,absent,_⟩ := Outside.saturated_scores 3 lin ha hb a b d many low
        by_cases more : ∃ p ∈ (A ∪ B)ᶜ, 3 ≤ Outside.degree Q p
        · obtain ⟨p,hp,degree⟩ := more
          refine Or.inr ⟨p,hp,decide_eq_true (Or.inr ?_)⟩
          let c := counts (colOf A B p) (starOf Q p)
          have pa : p ∉ A := fun h => (mem_compl.mp hp) (mem_union_left _ h)
          have pb : p ∉ B := fun h => (mem_compl.mp hp) (mem_union_right _ h)
          have total : c.oo+c.oa+c.ob+c.oi+c.ab = tdeg Q p := (capacities lin ha hb a b pa pb le).2.2.2.2
          have here := high p hp
          obtain ⟨oo,ab⟩ := Outside.layer_types lin ha hb a b p hp
          rw [absent] at oo
          have zero : c.oo = 0 := by simpa [Outside.hits] using oo.symm
          rw [ab] at here
          change tdeg Q p + c.ab < 4 at here
          change 3 ≤ tdeg Q p at degree
          change 3 ≤ c.oa+c.ob+c.oi ∧ c.oo = 0 ∧ c.ab = 0
          omega
        · push Not at more
          exact Or.inl (exception lin sz cap two ha hb a b d many low
            (fun x hx => by have := more x hx; omega))
    rcases choose with solved | ⟨p,hp,w⟩
    · exact solved
    apply colour_at_exterior sz cap lin cov two ha hb ne a b d hp
      (fun c => Fifty.wanted c = true) w _ large
      (fun _ hr hw => Fifty.boundary_colour hr hw small)
    intro c hw
    have h : 4 ≤ Sparse.weight c ∨ (3 ≤ c.oa+c.ob+c.oi ∧ c.oo=0 ∧ c.ab=0) :=
      of_decide_eq_true hw
    unfold Sparse.weight at *
    omega
end EFLTwoQuadTypes.Actual
