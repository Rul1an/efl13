module
public import EFL13.Rank5Local.Supply
@[expose] public section

namespace EFLSupplyReserve
open Finset LL EFL13Rank5

structure Layout (F : Finset Line) where
  L : Line
  hL : L ∈ F
  h5 : L.card = 5
  z₁ : P
  z₂ : P
  hz₁ : z₁ ∉ L
  hz₂ : z₂ ∉ L
  hzne : z₁ ≠ z₂
  cY : Line → Fin 6
  hHY_proper : ∀ M ∈ (Hp F L).filter (fun M => M ≠ L ∧ z₁ ∉ M ∧ z₂ ∉ M),
      ∀ N ∈ (Hp F L).filter (fun M => M ≠ L ∧ z₁ ∉ M ∧ z₂ ∉ M),
      M ≠ N → ¬ Disjoint M N → cY M ≠ cY N
  M₀ : Finset Line
  hM₀_sub : M₀ ⊆ (Hp F L).filter (fun M => M ≠ L ∧ (z₁ ∈ M ∨ z₂ ∈ M))
  hM₀_out : ∀ M ∈ M₀, M ∈ Out F L
  hM₀_disj : ∀ M ∈ M₀, ∀ N ∈ M₀, M ≠ N → Disjoint M N
  hM₀_cap : ∀ L₁₂ ∈ F, z₁ ∈ L₁₂ → z₂ ∈ L₁₂ →
      let C := if L₁₂ ∈ M₀ then 6 else 5
      ((thru (Hp F L) z₁).erase L₁₂ \ M₀).card ≤ C ∧
      ((thru (Hp F L) z₂).erase L₁₂ \ M₀).card ≤ C

structure Transport (F : Finset Line) extends Layout F where
  nr : Nat
  nb : Nat
  allowed : Finset (P × P)
  reserved : P → Finset (Fin 6)
  row : Fin nr → P
  block : Fin nb → P
  demandY : P → Nat
  legal : allowed ⊆ (E F L).filter (fun e => e.2 ≠ z₁ ∧ e.2 ≠ z₂)
  balance : nr + nb = allowed.card
  points : ∀ y, demandY y + EFLSupplyHall.multiplicity block y = BKW.degR allowed y
  anchored : ∀ i, row i ∈ L
  small : ∀ a ∈ L.powerset, ((univ : Finset (Fin nr)).filter (row · ∈ a)).card ≤
      ∑ y : P, min (demandY y) (allowed.filter (fun e => e.1 ∈ a ∧ e.2 = y)).card
  old : ∀ a ∈ az F L z₁ z₂, base F L z₁ z₂ a cY ⊆ reserved a
  rowcap : ∀ a ∈ az F L z₁ z₂, (reserved a).card ≤ 3
  colcap : ∀ c, ((az F L z₁ z₂).filter (c ∈ reserved ·)).card ≤ 3
  lists : ∀ e ∈ allowed, max (EFLSupplyHall.multiplicity row e.1) (demandY e.2) ≤
      (available (hy F L z₁ z₂) cY reserved e).card
  hLR : ∀ e ∈ (E F L).filter (fun e => e.2 ≠ z₁ ∧ e.2 ≠ z₂),
      let a := e.1
      let y := e.2
      let r1 := ((thru (Anc F L) a).filter (fun M => z₁ ∉ M ∧ z₂ ∉ M)).card
      let pZ := ((E F L).filter (fun f => f.1 = a ∧ (f.2 = z₁ ∨ f.2 = z₂))).card
      let exA := EFLSupplyHall.multiplicity row a
      let dY := ((thru (Hp F L) y).filter (fun M => M ≠ L ∧ z₁ ∉ M ∧ z₂ ∉ M)).card
      let qY := demandY y
      let ov0 := if ∃ M ∈ M₀, y ∈ M then 1 else 0
      let ov1 := r1 + pZ + exA + dY + qY - 6
      r F L a + (pZ + exA) + o F L y ≤ 7 + (ov0 + ov1) ∧
      d F L y + qY ≤ 4 + r F L a + ex F L a + (ov0 + ov1)

theorem Transport.colorable {F : Finset Line} (w : Transport F) (g : Space F)
    (cap : ∀ M ∈ F, M.card ≤ 5) (shape : countL F 5 = 1 ∧ countL F 4 ≤ 1) :
    EFL13Completion.Colorable F :=
  colorable_of_anchor_cuts g w.hL w.h5 cap (Or.inl ⟨shape.1,by exact shape.2.trans (by decide)⟩) w.hz₁ w.hz₂ w.hzne
    w.cY w.hHY_proper w.M₀ w.hM₀_sub w.hM₀_out w.hM₀_disj w.hM₀_cap w.allowed w.reserved w.row w.block w.demandY w.legal (by simpa only [Fintype.card_fin] using w.balance) w.points w.anchored w.small w.old w.rowcap w.colcap w.lists w.hLR

structure OneStar (F : Finset Line) extends Layout F where
  anchor : P
  possible : Finset P
  required : Finset P
  need : Nat
  legal : star anchor possible ⊆ (E F L).filter (fun e => e.2 ≠ z₁ ∧ e.2 ≠ z₂)
  sub : required ⊆ possible
  lower : required.card ≤ need
  upper : need ≤ possible.card
  cap : anchor ∈ az F L z₁ z₂ → (base F L z₁ z₂ anchor cY).card + need ≤ 3
  cuts : ∀ t ⊆ possible, t.card ≤
      (t.biUnion (EFLSupplyStar.pool (hy F L z₁ z₂) cY anchor)).card +
      (if t ⊆ required then 0 else possible.card - need)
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

theorem OneStar.colorable {F : Finset Line} (w : OneStar F) (g : Space F)
    (cap : ∀ M ∈ F, M.card ≤ 5) (shape : countL F 5 = 1 ∧ countL F 4 ≤ 1) :
    EFL13Completion.Colorable F :=
  colorable_of_star_cuts g w.hL w.h5 cap (Or.inl ⟨shape.1,by exact shape.2.trans (by decide)⟩) w.hz₁ w.hz₂ w.hzne
    w.cY w.hHY_proper w.M₀ w.hM₀_sub w.hM₀_out w.hM₀_disj w.hM₀_cap w.anchor w.possible w.required w.need w.legal w.sub w.lower w.upper w.cap w.cuts w.hLR

end EFLSupplyReserve
