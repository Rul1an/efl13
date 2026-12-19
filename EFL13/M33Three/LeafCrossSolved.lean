module
public import EFL13.M33Three.LeafCrossPlace
public import EFL13.M33Three.LeafPentSolved
@[expose] public section
namespace EFL13M33Three.Cross.Norm
open Finset EFL13Geometry EFL13Completion EFLFan Grid Outside
variable {Q : Family} {x y z : P}

open Outside.Regular.Leaf

theorem limbCount {g : Frame} (pivot : g.pivot ∈ tri Q)
    (h : Bool) (d : degree Q (g.hub h) = 4) : (g.limbs Q h).card = 3 := by
  have eq : g.limbs Q h = (atPt (tri Q) (g.hub h)).erase g.pivot := by
    ext L
    simp only [Frame.limbs,atPt,tri,mem_filter,mem_erase]
    constructor
    · exact fun ⟨m,n,t,i⟩ => ⟨n,⟨m,t⟩,i⟩
    · exact fun ⟨n,⟨m,t⟩,i⟩ => ⟨m,n,t,i⟩
  have hit : g.pivot ∈ atPt (tri Q) (g.hub h) := mem_filter.mpr ⟨pivot,g.hubIn h⟩
  change (atPt (tri Q) (g.hub h)).card = 4 at d
  rw [eq,card_erase_of_mem hit,d]

theorem linked (lin : Linear Q) (lo : ∀ L ∈ Q, 2 ≤ L.card)
    (hi : ∀ L ∈ Q, L.card ≤ 3) (join : Pent.joinedFour Q) : Colorable Q := by
  obtain ⟨cap,x,y,⟨ne,⟨T,t,i,j⟩,_⟩,dx,dy,four⟩ := join
  obtain ⟨z,xz,yz,rfl⟩ := third (mem_filter.mp t).2 i j ne
  obtain ⟨g,rfl,rfl,rfl,tags⟩ := place lin ne xz yz t four (cap z)
  apply Frame.sixty g Q ⟨lin,lo,hi,(mem_filter.mp t).1⟩ _ tags
  intro h
  apply limbCount t
  cases h
  · exact dx
  · exact dy

/-- All linear families of pairs and exactly eleven triples on thirteen points.
No assumption of completion or of the number of pair lines. -/
theorem eleven (lin : Linear Q) (lo : ∀ L ∈ Q, 2 ≤ L.card)
    (hi : ∀ L ∈ Q, L.card ≤ 3) (n : count Q 3 = 11) : Colorable Q :=
  Pent.Round.reduce lin lo hi n (linked lin lo hi)

end EFL13M33Three.Cross.Norm
