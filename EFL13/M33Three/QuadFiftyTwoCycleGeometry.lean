module
public import EFL13.M33Three.QuadFiftyTwoGeometry
public import EFL13.M33Three.QuadEightCycleCases
@[expose] public section

namespace EFLTwoQuadTypes.Actual
open EFL13Geometry EFL13Completion EFL13M33Stars EFL13M33Three EFL13RankSixCatalogue
open ClaudeM36 StarIso CodexTwoQuadClasses Finset TwoAnchors Outside

theorem through_52_of_cycle_palettes {Q : Family} (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (lin : Linear Q) (cov : Covers Q)
    (lines : Q.card ≤ 52) (two : count Q 4 = 2)
    (pal4 : CyclePalette true) (pal6 : CyclePalette false)
    (away : CoreSol (decoded [15,480])) (large : ∀ r ∈ remaining36, CoreSol (decoded r))
    (small : ∀ r ∈ Balanced.low 9, CoreSol (decoded r)) : Colorable Q := by
  have many : 8 ≤ count Q 3 := by have := two_quad_budget sz cap lin cov two; omega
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
        9 ≤ Balanced.value (counts (colOf A B p) (starOf Q p)) := by
      let O := (A ∪ B)ᶜ
      let S := fun p => 3 * (degree Q p + hits (layer Q O 1) p)
      have signature_bound (p) (hp : p ∈ O) (k : Nat) (w : k + hits (layer Q O 3) p ≤ S p) :
          k ≤ Balanced.value (counts (colOf A B p) (starOf Q p)) := by
        have pa : p ∉ A := fun h => (mem_compl.mp hp) (mem_union_left _ h)
        have pb : p ∉ B := fun h => (mem_compl.mp hp) (mem_union_right _ h)
        let c := counts (colOf A B p) (starOf Q p)
        have total : c.oo+c.oa+c.ob+c.oi+c.ab = tdeg Q p := (capacities lin ha hb a b pa pb le).2.2.2.2
        obtain ⟨oo,ab⟩ := Outside.layer_types lin ha hb a b p hp
        dsimp only [S,O] at w
        rw [oo,ab] at w
        change k + c.oo ≤ 3*(tdeg Q p+c.ab) at w
        change k ≤ 3*(c.oo+c.oa+c.ob+c.oi+c.ab+c.ab)-c.oo
        omega
      by_cases high : ∃ p ∈ O, 9 + hits (layer Q O 3) p ≤ S p
      · obtain ⟨p,hp,w⟩ := high
        exact Or.inr ⟨p,hp,signature_bound p hp 9 w⟩
      · push Not at high
        have low (p) (hp : p ∈ O) : S p ≤ 8 + hits (layer Q O 3) p := by have := high p hp; omega
        exact Or.inl (eight_cycles lin sz cap two ha hb a b d many low pal4 pal6)
    rcases choose with solved | ⟨p,hp,w⟩
    · exact solved
    apply colour_at_exterior sz cap lin cov two ha hb ne a b d hp
      (fun c => 9 ≤ Balanced.value c) w _ large
      (fun _ hr hw => Balanced.low_colour hr hw small)
    intro c hw
    unfold Balanced.value at hw
    omega
end EFLTwoQuadTypes.Actual
