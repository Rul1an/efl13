module
public import EFL13.M33Three.QuadNineRowBits
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows
open Finset LL EFL13Completion
open EFL13Geometry (Family)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
namespace Bits
abbrev Classes := List Rep
def choose (C : Classes) (i : Fin 12) := C[i.val]?.getD []
def checkClass (r : Rep) :=
  r.all fun x => r.all fun y => x == y || (x &&& y == 0)
def ok (s : Rep) (C : Classes) :=
  let has := stamp C.flatten
  decide (C.length ≤ 12) && C.all checkClass &&
    s.all (fun m => decide (m < 8192) && has.testBit m) &&
    (pairs &&& (has ||| shadows s) == pairs)

theorem assigned {C : Classes} (short : C.length ≤ 12) {m : ℕ}
    (h : (stamp C.flatten).testBit m = true) : ∃ i, m ∈ choose C i := by
  obtain ⟨r,hr,inr⟩ := List.mem_flatten.mp (stamp_sound h)
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hr
  refine ⟨⟨i,by omega⟩,?_⟩
  simpa [choose,List.getElem?_eq_getElem hi,e] using inr

theorem ok_sound {s : Rep} {C : Classes} (h : ok s C = true) :
    Clique.ValidK s (choose C) := by
  simp only [ok,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨short,good⟩,main⟩,cover⟩ := h
  refine ⟨fun m hm => ⟨(main m hm).1,assigned short (main m hm).2⟩,?_,?_⟩
  · intro x y ne
    obtain ⟨p,hx,hy⟩ := pair_bits x y ne
    have bit := on cover p
    rw [Nat.testBit_or,Bool.or_eq_true] at bit
    rcases bit with seen|skip
    · exact .inl (assigned short seen)
    obtain ⟨m,hm,sub⟩ := shadows_sound skip
    exact .inr ⟨m,hm,on sub hx,on sub hy⟩
  · intro i
    have valid : checkClass (choose C i) = true := by
      unfold choose
      cases eq : C[i.val]? with
      | none => rfl
      | some r => exact good r (List.mem_of_getElem? eq)
    intro x hx y hy ne
    have both := List.all_eq_true.mp (List.all_eq_true.mp valid x hx) y hy
    exact beq_iff_eq.mp ((Bool.or_eq_true_iff.mp both).resolve_left (fun h => ne (beq_iff_eq.mp h)))

end Bits
end EFL13M33Three.QuadNine.NineRows
