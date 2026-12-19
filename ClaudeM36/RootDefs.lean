module
public import ClaudeM36.QSide
public import EFL13.M33Three.PivotMap
@[expose] public section

/-! Gemeenschappelijke definities voor schakels 2 en 3. -/
namespace ClaudeM36
open Finset EFL13Geometry StarIso

/-- Multiset van randtypen bij een telvector (OO, OA, OB, OI, AB). -/
def mkM (c : EFLTwoQuadTypes.Counts) : Multiset (Multiset (Fin 5)) :=
  c.oo • {t00} + c.oa • {t01} + c.ob • {t02} + c.oi • {t03} + c.ab • {t12}

/-- De vaste kern: beide quads, de sterlijnen door `p` en de gedwongen paren `{p,x}`. -/
def coreOf (A B : Line) (p : Fin 13) (E : Finset (Finset (Fin 13))) : Family :=
  ({A, B} : Family) ∪ E.image (insert p) ∪
    (univ.filter (fun x => x ≠ p ∧ ∀ e ∈ E, x ∉ e)).image (fun x => ({p, x} : Line))

/-- Wat een opgeslagen wortel moet voldoen (per wortel met `decide` gecontroleerd). -/
def RootOK (a b : Nat) (p : Fin 13) (r : List Nat) : Prop :=
  let A := EFL13RankSixCatalogue.line a
  let B := EFL13RankSixCatalogue.line b
  let E := starOf (EFL13M33Stars.decoded r) p
  let col := colOf A B p
  (E.val.map (typ col) = mkM (EFLTwoQuadTypes.signature a b p.val r)) ∧
  (∀ e ∈ E, e.card = 2) ∧ (∀ e ∈ E, ∀ f ∈ E, e ≠ f → Disjoint e f) ∧
  EFL13M33Stars.decoded r = coreOf A B p E ∧ p ∉ A ∧ p ∉ B

instance (a b : Nat) (p : Fin 13) (r : List Nat) : Decidable (RootOK a b p r) := by
  unfold RootOK; infer_instance

end ClaudeM36
