module
@[expose] public section
namespace EFLOuter

/-- Decode little-endian fixed-width words; the length retains trailing zeros. -/
def packedWords (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, bits => bits % (2 ^ width) :: packedWords width n (bits >>> width)

end EFLOuter
