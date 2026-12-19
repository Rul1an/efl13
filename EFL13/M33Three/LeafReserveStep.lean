module
public import EFL13.M33Three.LeafReserveLoad
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Reserve
variable {x y p : P} {W : P → Finset C}

theorem step (h : Ready H R L c W) (m : i ∈ W x) (yl : y ∉ L)
    (edge : ({x,y} : Line) ∈ R) (miss : i ∉ used H c y) :
    Ready (insert {x,y} H) (R.erase {x,y}) L (give c x y i) (take W x i) := by
  obtain ⟨xl,_,free⟩ := h.localReq _ _ m
  have before (p) (j) (a : j ∈ take W x i p) : j ∈ W p ∧ (p = x → j ≠ i) := by
    by_cases eq : p = x
    · simp [take,eq] at a
      exact ⟨eq.symm ▸ a.2,fun _ => a.1⟩
    exact ⟨by simpa [take,eq] using a,fun e => (eq e).elim⟩
  refine ⟨paint h.ok (fun e => disjoint_left.mp h.dis e edge) free miss,?_,?_,?_,?_,?_,?_,?_⟩
  · intro S a b U u
    obtain ⟨ne,g⟩ := mem_erase.mp (b u)
    exact (disjoint_left.mp h.dis ((mem_insert.mp (a u)).resolve_left ne) g).elim
  · exact fun U a => h.pair U (mem_erase.mp a).2
  · intro p
    have := h.small p
    have eq := dec edge p
    by_cases pe : p = x
    · subst p
      simp only [take,ite_true,card_erase_of_mem m]
      simp at eq
      omega
    · simp only [take,ite_eq_right pe]
      omega
  · intro p a
    have := h.outer p a
    have := dec edge p
    omega
  · exact fun p a q b r d e f => h.inside p a q b r d (mem_erase.mp e).2 (mem_erase.mp f).2
  · intro p j a
    obtain ⟨u,v⟩ := before p j a
    obtain ⟨pl,sub,f⟩ := h.localReq p j u
    refine ⟨pl,fun q g => sub (near.mpr (mem_erase.mp (near.mp g)).2),?_⟩
    intro g
    obtain ⟨e,eq⟩ := (old g).resolve_right f
    exact v (e.resolve_right (fun k => yl (k ▸ pl))) eq.symm
  · exact fun p j a => (less xl m j).trans (h.cap p j (before p j a).1)

end Reserve
end EFL13M33Three.Outside.Regular.Leaf
