module
public import EFL13.M33Three.LeafCrossWitness
public import EFL13.M33Three.Cross44Catalog
@[expose] public section
namespace EFL13M33Three.Cross.Norm
open Finset EFL13Geometry
variable {A B C D : Line} {x y z : P}

open EFL13M33Three.Cross.Grid
variable {Q : Family}

theorem catalog_eq : lib = Frame.catalog := by rfl

theorem readMask (g : Frame) (L : Line) (noX : g.x ∉ L) (noY : g.y ∉ L)
    (n : Nat) (sm : n < 2048) (eq : ∀ p : P, n.testBit (g.lab p).val = decide (p ∈ L)) :
    g.code L = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 13
  · have surj := Finite.surjective_of_injective g.lab.injective
    obtain ⟨p,hp⟩ := surj ⟨i,hi⟩
    change (g.code L).testBit (⟨i,hi⟩ : P).val = n.testBit (⟨i,hi⟩ : P).val
    rw [← hp,eq]
    apply Bool.eq_iff_iff.mpr
    rw [g.bit,Frame.out,erase_eq_of_notMem noX,erase_eq_of_notMem noY,decide_eq_true_eq]
  · have le : 2048 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 11 ≤ i)
    rw [Nat.testBit_lt_two_pow ((g.bound L).trans_le le),Nat.testBit_lt_two_pow (sm.trans_le le)]

def Ext (Q : Family) (x y : P) (U : Line) := U ∈ Q ∧ U.card = 3 ∧ x ∉ U ∧ y ∉ U

theorem findModel (four : Four A B C D) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (exts : ∀ U, Ext Q x y U ↔ U = A ∨ U = B ∨ U = C ∨ U = D)
    (nz : flags A B C D z ≠ full) :
    ∃ g : Frame, g.x = x ∧ g.y = y ∧ g.z = z ∧ ∃ t ∈ Frame.catalog, g.Models Q t := by
  have a := (exts A).mpr (by simp)
  have b := (exts B).mpr (by simp)
  have c := (exts C).mpr (by simp)
  have d := (exts D).mpr (by simp)
  have fx : flags A B C D x = empty := by
    simp [flags,empty,a.2.2.1,b.2.2.1,c.2.2.1,d.2.2.1]
  have fy : flags A B C D y = empty := by
    simp [flags,empty,a.2.2.2,b.2.2.2,c.2.2.2,d.2.2.2]
  obtain ⟨w,e,sm,⟨ts,mem,lines⟩,bits,i,j,k⟩ := number four xy xz yz fx fy nz
  let g : Frame := ⟨x,y,z,e.toEmbedding,i,j,k⟩
  have eqA : g.code A = w.a := readMask g A a.2.2.1 a.2.2.2 _ (sm _ (by simp [Target.lines]))
    (fun p => congrArg Prod.fst (bits p))
  have eqB : g.code B = w.b := readMask g B b.2.2.1 b.2.2.2 _ (sm _ (by simp [Target.lines]))
    (fun p => congrArg (fun v => v.2.1) (bits p))
  have eqC : g.code C = w.c := readMask g C c.2.2.1 c.2.2.2 _ (sm _ (by simp [Target.lines]))
    (fun p => congrArg (fun v => v.2.2.1) (bits p))
  have eqD : g.code D = w.d := readMask g D d.2.2.1 d.2.2.2 _ (sm _ (by simp [Target.lines]))
    (fun p => congrArg (fun v => v.2.2.2) (bits p))
  rw [catalog_eq] at mem
  refine ⟨g,rfl,rfl,rfl,ts,mem,?_⟩
  intro n
  rw [lines,Target.lines,← eqA,← eqB,← eqC,← eqD]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨A,a.1,a.2.1,a.2.2.1,a.2.2.2,rfl⟩
    · exact ⟨B,b.1,b.2.1,b.2.2.1,b.2.2.2,rfl⟩
    · exact ⟨C,c.1,c.2.1,c.2.2.1,c.2.2.2,rfl⟩
    · exact ⟨D,d.1,d.2.1,d.2.2.1,d.2.2.2,rfl⟩
  · rintro ⟨U,u,t,r,s,rfl⟩
    rcases (exts U).mp ⟨u,t,r,s⟩ with rfl|rfl|rfl|rfl <;> simp

end EFL13M33Three.Cross.Norm
