module
public meta import Lean
public meta section
namespace RecSquare
open Lean Elab Term

/-- An m-bit prefix followed by the Boolean outer square of one n-bit row.
    The original range checks compare these literals with the actual input plane. -/
def expand (m n packed : Nat) : Nat := Id.run do
  let row := packed >>> m
  let mut square := 0
  for i in [:n] do
    if row.testBit i then square := square ||| (row <<< (n*i))
  return (packed % (1 <<< m)) ||| (square <<< m)

elab "recSquare% " m:num n:num p:num : term => do
  let a := m.getNat
  let b := n.getNat
  let z := p.getNat
  if a > 512 || b > 600 || b == 0 || z >>> (a+b) != 0 then
    throwError "bad reciprocal square dimensions or word"
  return mkNatLit (expand a b z)
end RecSquare
