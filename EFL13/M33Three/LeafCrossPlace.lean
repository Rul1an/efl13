module
public import EFL13.M33Three.LeafCrossModel
public import EFL13.M33Three.LeafPentCut
@[expose] public section
namespace EFL13M33Three.Cross.Norm
open Finset EFL13Geometry EFL13Completion EFLFan Grid Outside
variable {Q : Family} {x y z : P}

def rest (Q : Family) (x y : P) := tri Q \ (atPt (tri Q) x ∪ atPt (tri Q) y)

theorem memRest {U : Line} : U ∈ rest Q x y ↔ Ext Q x y U := by
  simp only [rest,mem_sdiff,mem_union,atPt,mem_filter,Ext,tri]
  constructor
  · rintro ⟨⟨m,t⟩,e⟩
    exact ⟨m,t,fun i => e (.inl ⟨⟨m,t⟩,i⟩),fun i => e (.inr ⟨⟨m,t⟩,i⟩)⟩
  · rintro ⟨m,t,i,j⟩
    exact ⟨⟨m,t⟩,fun e => e.elim (fun l => i l.2) (fun l => j l.2)⟩

theorem third {T : Line} (t : T.card = 3) (m : x ∈ T) (n : y ∈ T) (ne : x ≠ y) :
    ∃ z, x ≠ z ∧ y ≠ z ∧ T = {x,y,z} := by
  have sm : ((T.erase x).erase y).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,n⟩),card_erase_of_mem m,t]
  obtain ⟨z,h⟩ := card_eq_one.mp sm
  have mv := mem_erase.mp (show z ∈ (T.erase x).erase y by rw [h];simp)
  refine ⟨z,(mem_erase.mp mv.2).1.symm,mv.1.symm,?_⟩
  rw [← h,insert_erase (mem_erase.mpr ⟨ne.symm,n⟩),insert_erase m]

theorem notAll {A B C D : Line} (pivot : ({x,y,z} : Line) ∈ tri Q)
    (cnt : (rest Q x y).card = 4) (tab : rest Q x y = {A,B,C,D})
    (cap : degree Q z ≤ 4) : flags A B C D z ≠ full := by
  intro all
  simp [flags,full] at all
  have sub : rest Q x y ⊆ (atPt (tri Q) z).erase {x,y,z} := by
    intro U m
    obtain ⟨q,t,i,_⟩ := memRest.mp m
    refine mem_erase.mpr ⟨fun eq => i (by rw [eq];simp),mem_filter.mpr ⟨mem_filter.mpr ⟨q,t⟩,?_⟩⟩
    rw [tab] at m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact all.1
    · exact all.2.1
    · exact all.2.2.1
    · exact all.2.2.2
  have le := card_le_card sub
  rw [cnt,card_erase_of_mem (show ({x,y,z} : Line) ∈ atPt (tri Q) z from mem_filter.mpr ⟨pivot,by simp⟩)] at le
  change (atPt (tri Q) z).card ≤ 4 at cap
  omega

theorem place (lin : Linear Q) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (pivot : ({x,y,z} : Line) ∈ tri Q) (cnt : (rest Q x y).card = 4)
    (cap : degree Q z ≤ 4) :
    ∃ g : Frame, g.x = x ∧ g.y = y ∧ g.z = z ∧ ∃ t ∈ Frame.catalog, g.Models Q t := by
  obtain ⟨A,B,C,D,ab,ac,ad,bc,bd,cd,tab⟩ := card_eq_four.mp cnt
  have ex (U) : Ext Q x y U ↔ U = A ∨ U = B ∨ U = C ∨ U = D := by
    rw [← memRest,tab]
    simp
  have a := (ex A).mpr (by simp)
  have b := (ex B).mpr (by simp)
  have c := (ex C).mpr (by simp)
  have d := (ex D).mpr (by simp)
  have four : Four A B C D :=
    ⟨a.2.1,b.2.1,c.2.1,d.2.1,lin _ a.1 _ b.1 ab,lin _ a.1 _ c.1 ac,
     lin _ b.1 _ c.1 bc,lin _ a.1 _ d.1 ad,lin _ b.1 _ d.1 bd,lin _ c.1 _ d.1 cd⟩
  exact findModel four xy xz yz ex (notAll pivot cnt tab cap)

end EFL13M33Three.Cross.Norm
