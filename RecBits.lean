module
public meta import Lean
public meta section
namespace RecBits
open Lean Elab Term

/-- Strictly increasing set bits, low index first. The high bit is a sentinel. -/
elab "recBits% " width:num packed:num : term => do
  let w := width.getNat
  let mut word := packed.getNat
  if w == 0 || w > 16 || word == 0 || word.log2 % w != 0 then
    throwError "bad reciprocal bitset width"
  let mut mask := 0
  let mut lower := 0
  for _ in [:word.log2 / w] do
    let i := word % (1 <<< w)
    if i < lower then throwError "unordered reciprocal bitset"
    lower := i + 1
    mask := mask ||| (1 <<< i)
    word := word >>> w
  if word != 1 then throwError "bad reciprocal bitset end"
  return mkNatLit mask
end RecBits
