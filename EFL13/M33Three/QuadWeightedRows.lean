module
public import EFL13.M33Three.QuadFourteenCentre
public import EFL13.M33Three.QuadLayerTypes
public import EFL13.M33Three.QuadWeightedRoots
public import EFL13.M33Three.TwoAnchors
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

private theorem numeric_centre (five : Bool) {Q : Family} (lin : Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4) (meet : (A ∩ B).card = 1)
    (many : (if five then 17 else 14) ≤ count Q 3) :
    ∃ p ∈ (A ∪ B)ᶜ, 4 ≤ tdeg Q p ∧ strongKey five (counts (colOf A B p) (starOf Q p)) = true := by
  have total (p : Fin 13) (hp : p ∈ (A ∪ B)ᶜ) := (capacities lin ha hb a b
    (fun h => (mem_compl.mp hp) (mem_union_left _ h)) (fun h => (mem_compl.mp hp) (mem_union_right _ h))
    (p := p) (by omega)).2.2.2.2
  cases five with
  | true =>
    obtain ⟨p,hp,hd⟩ := Outside.exterior_five lin ha hb a b meet many
    change 5 ≤ tdeg Q p at hd
    exact ⟨p,mem_compl.mpr hp,by omega,by simpa [strongKey,total p (mem_compl.mpr hp)] using hd⟩
  | false =>
    obtain ⟨p,hp,hd⟩ := Outside.fourteen_centre lin ha hb a b meet many
    obtain ⟨h3,h1⟩ := Outside.layer_types lin ha hb a b p hp
    rcases hd with high | ⟨four,ratio⟩
    · change 5 ≤ tdeg Q p at high
      exact ⟨p,hp,by omega,by simp [strongKey,total p hp,high]⟩
    · rw [h3,h1] at ratio
      exact ⟨p,hp,four,by simp [strongKey,ratio]⟩

/-- All configurations of the indicated rows, including disjoint anchors. -/
theorem weighted_rows (five : Bool) {Q : Family} (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (lin : Linear Q) (cov : Covers Q)
    (many : (if five then 17 else 14) ≤ count Q 3) (two : count Q 4 = 2)
    (away : CoreSol (decoded [15,480]))
    (touch : ∀ r ∈ colourTargets five, CoreSol (decoded r)) : Colorable Q := by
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
  · obtain ⟨p,hp,hd,hk⟩ := numeric_centre five lin ha hb a b d many
    have pa : p ∉ A := fun h => (mem_compl.mp hp) (mem_union_left _ h)
    have pb : p ∉ B := fun h => (mem_compl.mp hp) (mem_union_right _ h)
    obtain ⟨r,hr,hs⟩ := root_intersecting lin ha hb a b pa pb d hd
    obtain ⟨σ,hcol,hstar⟩ := conjugate (col := colOf A B p) (col' := colOf (line 15) (line 120) 7)
      (star_of lin) (MaskStars.stars1 r hr)
      (fun c => by rw [class_exact a b pa pb le c,classes1 c,d])
      (by rw [types_eq lin ha hb a b,StarSignature.first1 r hr]; exact congrArg mkM hs.symm)
    have eq := (transport σ pa pb (by decide) (by decide) hcol hstar).trans (MaskStars.core1 r hr).symm
    have sol := weighted_root_colour hr (by rw [hs]; exact hk) touch
    have sub := core_sub sz cap cov two ha hb ne a b pa pb
    exact core_orbit σ eq sol Q lin sz sub (contain_long cap two sub
      (mem_union_left _ (mem_union_left _ (mem_insert_self _ _)))
      (mem_union_left _ (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)))) ne a b)

end EFLTwoQuadTypes.Actual
