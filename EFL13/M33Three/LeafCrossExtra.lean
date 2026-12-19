module
public import EFL13.M33Three.LeafCrossReserve
@[expose] public section
namespace EFL13M33Three.Cross.Norm
open Finset EFL13Geometry EFL13Completion EFLFan Grid Outside
variable {Q : Family} {x y z : P} {L : Line}

/-- Deleting an exterior line does not change any star avoiding it. -/
theorem degreeAway (m : z ∉ L) : degree (Q.erase L) z = degree Q z := by
  have eq : atPt (tri (Q.erase L)) z = atPt (tri Q) z := by
    ext M
    simp only [atPt,tri,mem_filter,mem_erase]
    exact ⟨fun ⟨⟨⟨_,q⟩,t⟩,i⟩ => ⟨⟨q,t⟩,i⟩,
      fun ⟨⟨q,t⟩,i⟩ => ⟨⟨⟨fun e => m (e ▸ i),q⟩,t⟩,i⟩⟩
  exact congrArg Finset.card eq

theorem restErase : rest (Q.erase L) x y = (rest Q x y).erase L := by
  ext M
  simp only [memRest,mem_erase,Ext,and_assoc]

theorem spareLine (five : (rest Q x y).card = 5) (cap : degree Q z ≤ 4) :
    ∃ U ∈ rest Q x y, z ∉ U := by
  by_contra! h
  have sub : rest Q x y ⊆ atPt (tri Q) z := by
    intro U m
    obtain ⟨q,t,_⟩ := memRest.mp m
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨q,t⟩,h U m⟩
  have := card_le_card sub
  change (atPt (tri Q) z).card ≤ 4 at cap
  omega

def ReserveFour (l r : Nat) : Prop :=
  ∀ (Q : Family) (g : Frame), g.Space Q → g.pivot ∈ tri Q →
    degree Q g.x = l → degree Q g.y = r →
    ∀ ts ∈ Frame.catalog, g.Models Q ts → Frame.Reserved Q {g.pivot}

theorem oldFour : ReserveFour 4 4 := by
  intro Q g s pivot dx dy ts h modl
  apply s.fromModelReserved modl (Frame.allSixty ts h)
  intro k
  apply limbCount pivot
  cases k
  · exact dx
  · exact dy

theorem dropOne {l r : Nat} (books : ReserveFour l r)
    (lin : Linear Q) (lo : ∀ L ∈ Q, 2 ≤ L.card) (hi : ∀ L ∈ Q, L.card ≤ 3)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (pivot : ({x,y,z} : Line) ∈ tri Q)
    (dx : degree Q x = l) (dy : degree Q y = r) (cap : degree Q z ≤ 4)
    (five : (rest Q x y).card = 5) : Colorable Q := by
  obtain ⟨U,u,miss⟩ := spareLine five cap
  obtain ⟨_,_,a,b⟩ := memRest.mp u
  have cut : Linear (Q.erase U) :=
    fun A m B n => lin A (mem_erase.mp m).2 B (mem_erase.mp n).2
  have t : ({x,y,z} : Line) ∈ tri (Q.erase U) :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => a (by rw [← e];simp),(mem_filter.mp pivot).1⟩,
      (mem_filter.mp pivot).2⟩
  have four : (rest (Q.erase U) x y).card = 4 := by
    rw [restErase,card_erase_of_mem u,five]
  obtain ⟨g,gx,gy,gz,ts,h,modl⟩ := place cut xy xz yz t four ((degreeAway miss).trans_le cap)
  have pe : g.pivot = {x,y,z} := by rw [Frame.pivot,gx,gy,gz]
  have sp : g.Space (Q.erase U) :=
    ⟨cut,fun A m => lo A (mem_erase.mp m).2,fun A m => hi A (mem_erase.mp m).2,
     pe.symm ▸ (mem_filter.mp t).1⟩
  have res := books _ g sp (pe.symm ▸ t) (by rw [gx,degreeAway a,dx])
    (by rw [gy,degreeAway b,dy]) ts h modl
  apply Frame.Reserved.colour (D:=insert U {g.pivot})
  apply res.add
  intro M m p hp j
  rw [mem_singleton.mp m,pe] at j
  simp only [mem_insert,mem_singleton] at j
  rcases j with rfl|rfl|rfl
  · exact a hp
  · exact b hp
  · exact miss hp

theorem fourFour (lin : Linear Q) (lo : ∀ L ∈ Q, 2 ≤ L.card) (hi : ∀ L ∈ Q, L.card ≤ 3)
    (ne : x ≠ y) (pivot : ∃ T ∈ tri Q, x ∈ T ∧ y ∈ T)
    (dx : degree Q x = 4) (dy : degree Q y = 4) (top : ∀ v, degree Q v ≤ degree Q x)
    (five : (rest Q x y).card = 5) : Colorable Q := by
  obtain ⟨T,t,i,j⟩ := pivot
  obtain ⟨z,xz,yz,rfl⟩ := third (mem_filter.mp t).2 i j ne
  exact dropOne oldFour lin lo hi ne xz yz t dx dy ((top z).trans dx.le) five

end EFL13M33Three.Cross.Norm
