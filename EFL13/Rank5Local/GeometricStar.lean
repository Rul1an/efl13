module
public import EFL13.Rank5Local.ExteriorChoice
public import EFL13.Rank5Local.SupplyWitness
@[expose] public section

namespace EFLSupplyReserve
open Finset LL EFL13Rank5

/-- All input fields describe incidences, counts, or fixed geometric choices. -/
structure GeometricStar (F : Finset Line) where
  L : Line
  hL : L ∈ F
  h5 : L.card = 5
  z₁ : P
  z₂ : P
  hz₁ : z₁ ∉ L
  hz₂ : z₂ ∉ L
  hzne : z₁ ≠ z₂
  M₀ : Finset Line
  hM₀_sub : M₀ ⊆ (Hp F L).filter (fun M => M ≠ L ∧ (z₁ ∈ M ∨ z₂ ∈ M))
  hM₀_out : ∀ M ∈ M₀, M ∈ Out F L
  hM₀_disj : ∀ M ∈ M₀, ∀ N ∈ M₀, M ≠ N → Disjoint M N
  hM₀_cap : ∀ L₁₂ ∈ F, z₁ ∈ L₁₂ → z₂ ∈ L₁₂ →
      let C := if L₁₂ ∈ M₀ then 6 else 5
      ((thru (Hp F L) z₁).erase L₁₂ \ M₀).card ≤ C ∧
      ((thru (Hp F L) z₂).erase L₁₂ \ M₀).card ≤ C
  anchor : P
  possible : Finset P
  required : Finset P
  need : Nat
  legal : star anchor possible ⊆ (E F L).filter (fun e => e.2 ≠ z₁ ∧ e.2 ≠ z₂)
  sub : required ⊆ possible
  lower : required.card ≤ need
  upper : need ≤ possible.card
  cap : anchor ∈ az F L z₁ z₂ →
    ((thru (Anc F L) anchor).filter (fun M => z₁ ∉ M ∧ z₂ ∉ M)).card + need ≤ 3
  geometric :
    ((∀ i, 0 < i → i ≤ required.card →
      (required.filter (fun x => 6 - (EFLSupplyStar.hits (hy F L z₁ z₂) anchor x).card < i)).card < i) ∧
     (∀ i, 0 < i → i ≤ need →
      (possible.filter (fun x => 6 - (EFLSupplyStar.hits (hy F L z₁ z₂) anchor x).card < i)).card < possible.card-need+i)) ∨
    (need = 2 ∧ required = ∅ ∧ (∀ M ∈ hy F L z₁ z₂, anchor ∉ M) ∧
      (∀ y ∈ possible, (EFLSupplyStar.hits (hy F L z₁ z₂) anchor y).card ≤ 5) ∧
      ∀ M ∈ hy F L z₁ z₂, (∃ x ∈ possible, x ∈ M) ∧ (∃ x ∈ possible, x ∉ M))
  hLR : ∀ e ∈ (E F L).filter (fun e => e.2 ≠ z₁ ∧ e.2 ≠ z₂),
      ∀ n : Nat, (if e.2 ∈ required then 1 else 0) ≤ n →
      n ≤ (if e.2 ∈ possible then 1 else 0) →
      let a := e.1
      let y := e.2
      let r1 := ((thru (Anc F L) a).filter (fun M => z₁ ∉ M ∧ z₂ ∉ M)).card
      let pZ := ((E F L).filter (fun f => f.1 = a ∧ (f.2 = z₁ ∨ f.2 = z₂))).card
      let exA := if a = anchor then need else 0
      let dY := ((thru (Hp F L) y).filter (fun M => M ≠ L ∧ z₁ ∉ M ∧ z₂ ∉ M)).card
      let qY := n
      let ov0 := if ∃ M ∈ M₀, y ∈ M then 1 else 0
      let ov1 := r1 + pZ + exA + dY + qY - 6
      r F L a + (pZ + exA) + o F L y ≤ 7 + (ov0 + ov1) ∧
      d F L y + qY ≤ 4 + r F L a + ex F L a + (ov0 + ov1)

theorem GeometricStar.colorable {F : Finset Line} (w : GeometricStar F) (g : Space F)
    (bound : ∀ M ∈ F, M.card ≤ 5) (shape : countL F 5 = 1 ∧ countL F 4 ≤ 1) :
    EFL13Completion.Colorable F := by
  rcases EFLPasch.six_actual g bound w.hL w.h5 w.hz₁ w.hz₂ w.hzne with done | ⟨init,ok⟩
  · exact done
  let H := hy F w.L w.z₁ w.z₂
  have pick : ∃ c : Line → Fin 6, EFLSupplyRecolor.Proper H c ∧
      ∀ t ⊆ w.possible, t.card ≤ (t.biUnion (EFLSupplyStar.pool H c w.anchor)).card +
      (if t ⊆ w.required then 0 else w.possible.card-w.need) := by
    rcases w.geometric with ⟨req,opt⟩ | ⟨two,empty,unused,deg,cross⟩
    · exact ⟨init,ok,EFLSupplyDegrees.geometric_cuts H w.anchor w.possible w.required w.need w.lower w.upper req opt init⟩
    · have large := w.upper
      rw [two] at large
      simpa only [two,empty] using EFLSupplyRecolor.two_cuts H w.possible w.anchor init ok (by omega) unused deg cross
  obtain ⟨c,proper,cuts⟩ := pick
  apply colorable_of_star_cuts g w.hL w.h5 bound (Or.inl ⟨shape.1,shape.2.trans (by decide)⟩)
    w.hz₁ w.hz₂ w.hzne c proper w.M₀ w.hM₀_sub w.hM₀_out w.hM₀_disj w.hM₀_cap
    w.anchor w.possible w.required w.need w.legal w.sub w.lower w.upper _ cuts w.hLR
  intro ha
  exact (Nat.add_le_add_right Finset.card_image_le _).trans (w.cap ha)

end EFLSupplyReserve
