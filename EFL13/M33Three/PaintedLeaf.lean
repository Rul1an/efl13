module
public import EFL13.Tree
@[expose] public section

namespace EFLPaintedLeaf
def keep (m a : Nat) := m == a || ((m &&& a) &&& ((m &&& a)-1) == 0) || decide (8192 ≤ a)
def compatible (a b : Nat) := a &&& b == 0 ||
  ((a &&& b) &&& ((a &&& b)-1) != 0 && decide (a < 8192) && decide (b < 8192))

def classOK : List Nat → Nat → List Nat → Bool
  | [], _, _ => true
  | a :: as, used, prev =>
    (used &&& a == 0 || prev.all (fun q => compatible q a)) && classOK as (used ||| a) (a :: prev)

def lineBits : List Nat → Nat
  | [] => 0
  | a :: as => 2^a ||| lineBits as

def paintedBits : List (List Nat) → Nat
  | [] => 0
  | g :: gs => lineBits g ||| paintedBits gs

/-- The asserted cover word is supplied as a numeral and checked once. A missing
short line must conflict with some required line. -/
def accepts (ms : List Nat) (classes : List (List Nat)) (painted : Nat) : Bool :=
  decide (classes.length ≤ 13) && classes.all (fun g => classOK g 0 []) &&
    (paintedBits classes == painted) && ms.all painted.testBit &&
    (EFLTree.shortMasks 13).all (fun a => painted.testBit a || !(ms.all fun m => keep m a))

end EFLPaintedLeaf
