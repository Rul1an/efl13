module
public import EFL13.M33Three.LeafCrossPerm
@[expose] public section
namespace EFL13M33Three.Cross.Norm
open Finset EFL13Geometry
variable {A B C D : Line} {x y z : P}

abbrev empty : Kind := (false,false,false,false)
abbrev full : Kind := (true,true,true,true)
def Small (w : Target) := ∀ n ∈ w.lines, n < 2048

theorem unpack {w : Target} {s : Sig} {k : Kind} (ok : w.accept lib s k) :
    Small w ∧ (∃ ts ∈ lib, ∀ n, n ∈ ts ↔ n ∈ w.lines) ∧
    w.kind 10 = k ∧ ∀ z, w.pop z = s.want z := by
  simp only [Target.accept,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    decide_eq_true_eq,List.contains_iff_mem] at ok
  obtain ⟨⟨⟨left,right⟩,atZ⟩,counts⟩ := ok
  refine ⟨fun n m => (left n m).1,?_,atZ,fun z => counts z (memKinds z)⟩
  cases h : lib[w.id]? with
  | none =>
    have := (left w.a (by simp [Target.lines])).2
    simp [h] at this
  | some ts =>
    rw [h] at left right
    exact ⟨ts,List.mem_of_getElem? h,fun n => ⟨right n,fun m => (left n m).2⟩⟩

theorem Small.blank {w : Target} (sm : Small w) {p : P} (hi : 11 ≤ p.val) :
    paintType w p = empty := by
  have clear (n) (m : n ∈ w.lines) : n.testBit p.val = false := by
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (sm n m)
      (Nat.pow_le_pow_right (by decide : 0 < 2) hi))
  simp only [paintType,Target.kind,empty]
  rw [clear w.a (by simp [Target.lines]),clear w.b (by simp [Target.lines]),
      clear w.c (by simp [Target.lines]),clear w.d (by simp [Target.lines])]

theorem occupancy {f : P → Kind} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (fx : f x = empty) (fy : f y = empty) :
    2 ≤ pop f empty ∧ (if f z = empty then 2 else 0) < pop f (f z) := by
  have sub : ({x,y} : Line) ⊆ univ.filter (fun p => f p = empty) := by simp [insert_subset_iff,singleton_subset_iff,fx,fy]
  have sub2 := card_le_card sub
  rw [card_pair xy] at sub2
  refine ⟨sub2,?_⟩
  split
  next e =>
    rw [e]
    have k : ({z,x,y} : Line) ⊆ univ.filter (fun p => f p = empty) := by simp [insert_subset_iff,singleton_subset_iff,fx,fy,e]
    have big := card_le_card k
    rw [card_insert_of_notMem (by simp [xz.symm,yz.symm]),card_pair xy] at big
    exact big
  next => exact card_pos.mpr ⟨z,by simp⟩

theorem number (four : Four A B C D) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (fx : flags A B C D x = empty) (fy : flags A B C D y = empty)
    (nz : flags A B C D z ≠ full) :
    ∃ (w : Target) (e : Equiv.Perm P), Small w ∧ (∃ ts ∈ lib, ∀ n, n ∈ ts ↔ n ∈ w.lines) ∧
      (∀ p, paintType w (e p) = flags A B C D p) ∧ e x = 11 ∧ e y = 12 ∧ e z = 10 := by
  obtain ⟨lo,haveZ⟩ := occupancy xy xz yz fx fy
  obtain ⟨ok,population⟩ := profile four lo
  rw [population] at haveZ
  obtain ⟨w,good⟩ := target _ ok (flags A B C D z)
    (Bool.and_eq_true_iff.mpr ⟨decide_eq_true nz,decide_eq_true haveZ⟩)
  obtain ⟨sm,ts,atZ,cnt⟩ := unpack good
  have same (i) : pop (flags A B C D) i = pop (paintType w) i := by
    rw [population,pop_eq,cnt]
  obtain ⟨e,matchAll,i,j,k⟩ := pinThree same xy xz yz
    ((sm.blank (by decide : 11 ≤ (11 : P).val)).trans fx.symm)
    ((sm.blank (by decide : 11 ≤ (12 : P).val)).trans fy.symm) atZ
  exact ⟨w,e,sm,ts,matchAll,i,j,k⟩

end EFL13M33Three.Cross.Norm
