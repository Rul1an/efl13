module
public meta import Lean.Elab.Term
public meta section

/- Only literal construction. The checking propositions and the kernel stay unchanged. -/
namespace EFLPairLiteral
open Lean Elab Term

private def literalList (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x rest => mkApp3 (mkConst ``List.cons [.zero]) ty x rest)
    (mkApp (mkConst ``List.nil [.zero]) ty)

private def nums (s : String) : TermElabM Expr := do
  let ns ← (if s.isEmpty then [] else s.splitOn ",").mapM fun v => do
    let some n := v.toNat? | throwError "expected a natural number"
    pure (mkRawNatLit n)
  pure (literalList (mkConst ``Nat) ns)

elab "eflNums%" s:str : term => nums s.getString
elab "eflRows%" s:str : term => do
  let rows ← (s.getString.splitOn "|").mapM nums
  pure (literalList (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) rows)

example : eflNums% "15,120,0" = [15,120,0] := rfl
example : eflRows% "15,120||3" = [[15,120],[],[3]] := rfl
end EFLPairLiteral
