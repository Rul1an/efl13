module
public import EFL13.M33Three.TenRawThree
public import EFL13.M33Three.MaskCompletion

@[expose] public section
namespace EFL13M33Three.TenTriplePalette
open EFL13M33Three.NineMatch EFL13M33Three.TenSlots EFL13M33Stars
def firstA (k : Bool) : Pairing := if k then [(7,11),(8,12),(9,10)] else [(7,8),(9,10),(11,12)]
def firstB (k : Bool) : Pairing := if k then [(3,11),(4,12),(5,6)] else [(3,4),(5,6),(11,12)]
abbrev Row := Pairing × List (List Nat)
def check (a b : Bool) (x : Row) := FreeColour.check
  (MaskCompletion.filled (whole (firstA a) (firstB b) x.1)) x.2 13
theorem solve (a b : Bool) (rs : List Row) (checks : rs.all (check a b) = true)
    {r : Pairing} (covered : r ∈ rs.map Prod.fst) :
    EFLCritical.Colorable (decoded (MaskCompletion.filled (whole (firstA a) (firstB b) r))) 13 := by
  obtain ⟨⟨w,cs⟩,h,rfl⟩ := List.mem_map.mp covered
  exact FreeColour.certified (List.all_eq_true.mp checks _ h)
end EFL13M33Three.TenTriplePalette
