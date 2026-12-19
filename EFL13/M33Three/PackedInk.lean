module
public import EFL13.M33Three.TrianglePlanes
@[expose] public section
namespace EFL13M33Three.Triangle.Packed
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars ExtraPalette Finset

abbrev Ink := Nat × Nat
def draw (base : List Nat) (size : Nat) (ink : Ink) := plan base size ink.1 ink.2

theorem chosen_draw (base : List Nat) {size i : Nat} (hi : i<size) (ink : Ink) :
    chosen (draw base size ink) i = nibble ink.2 i := by
  simp [chosen,draw,plan,List.getElem?_range hi]

private theorem pack_map {α β : Type} (f : β → Bool) (g : α → β) (xs : List α) :
    pack f (xs.map g)=pack (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,pack,ih]

def inkPlanes (ink : List Ink) (i : Nat) : Planes :=
  ⟨pack (fun t => decide (nibble t.2 i<13)) ink,
   pack (fun t => (nibble t.2 i).testBit 0) ink,pack (fun t => (nibble t.2 i).testBit 1) ink,
   pack (fun t => (nibble t.2 i).testBit 2) ink,pack (fun t => (nibble t.2 i).testBit 3) ink⟩

theorem planes_of_ink {ps : List Plan} {base : List Nat} {n i : Nat} {ink : List Ink}
    (eq : ps=ink.map (draw base n)) (hi : i<n) : planes ps i=inkPlanes ink i := by
  simp only [eq,planes,pack_map,chosen_draw _ hi,inkPlanes]
end EFL13M33Three.Triangle.Packed
