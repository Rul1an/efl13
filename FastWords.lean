module
public meta import PairDecoder
public meta section
namespace PairDecoder
open Lean Elab Command

/-- Generate a term for the unchanged checker. The final conversion to true
    and each step of the Excludes chain must be validated by Lean. -/
elab "coverTerm% " idx:num packed:num : term => do
  let i := toString idx.getNat
  let ns ← getCurrNamespace
  let mut tail := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)
  let mut bits := mkRawNatLit 0
  let mut rule := mkConst `EFLWordCover.empty
  for x in (digits packed.getNat).reverse do
    let m := mkRawNatLit x
    let v := mkConst (`EFLMaskTable ++ Name.mkSimple ("b" ++ toString x))
    let ck := mkConst (`EFLMaskTable ++ Name.mkSimple ("c" ++ toString x))
    rule := mkApp6 (mkConst `EFLWordCover.cons) m v tail bits ck rule
    bits := mkApp2 (mkConst ``Nat.lor) v bits
    tail := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) m tail
  let named := fun stem => mkConst (ns ++ Name.mkSimple (stem ++ i))
  let verified := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  return mkApp8 (mkConst `EFLSnel.accepts_of_blad)
    (named "ms") (named "gs") (named "b") bits
    (mkConst `EFLMaskTable.allShortBits) (mkConst `EFLMaskTable.all_short) rule verified

elab "cw " n:num u:num v:num : command => do
  let ms := digits u.getNat
  let i := toString n.getNat
  let (g,p) ← rows ms v.getNat
  emit ("noncomputable def ms" ++ i ++ " : List Nat := " ++ lit ms)
  emit ("noncomputable def gs" ++ i ++ " : List (List Nat) := (eflRows% \"" ++ g ++ "\")")
  emit ("noncomputable def b" ++ i ++ " : Nat := " ++ toString p)
  emit ("theorem ok" ++ i ++ " : EFLPaintedLeaf.accepts ms" ++ i ++ " gs" ++ i ++ " b" ++ i ++
    " = true := coverTerm% " ++ i ++ " " ++ toString u.getNat)
end PairDecoder
