module
public import EFL13.M33Three.LeafOneEnd
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace DoubleStar
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {x y z p : P} {U V W T D : Line} {B S : Family} {f : Line → Line}

def Separate (B : Family) :=
  ∀ U ∈ B, ∀ V ∈ B, U ≠ V → Disjoint U V

theorem byBlocks (M : Finset Family) (bound : M.card ≤ 6)
    (clean : ∀ F ∈ M, Separate F) (cover : ∀ T ∈ S, ∃ F ∈ M, T ∈ F) : Six S := by
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥M ≤ Fintype.card C by rw [Fintype.card_coe,Fintype.card_fin]; exact bound)
  have pick (T) (h : T ∈ S) : ∃ k : C, ∃ F : ↥M, i F = k ∧ T ∈ F.val := by
    obtain ⟨F,u,v⟩ := cover T h
    exact ⟨_,⟨F,u⟩,rfl,v⟩
  choose! c hc using pick
  refine ⟨c,?_⟩
  intro U m V n ne hit e
  obtain ⟨F,g,a⟩ := hc U m
  obtain ⟨G,h,b⟩ := hc V n
  have eq := i.injective (g.trans (e.trans h.symm))
  subst G
  obtain ⟨x,hx⟩ := hit
  exact disjoint_left.mp (clean _ F.property U a V b ne) (mem_inter.mp hx).1 (mem_inter.mp hx).2

def share (U V D T W : Line) : Family :=
  insert W ((if W = D then {U} else ∅) ∪ (if W = T then {V} else ∅))

theorem shared (pair : Disjoint U V) (du : Disjoint U D) (tv : Disjoint V T)
    (W : Line) : Separate (share U V D T W) := by
  have r := pair.symm
  have d := du.symm
  have t := tv.symm
  intro A a B b h
  unfold share at a b
  split_ifs at a b <;> simp only [mem_insert,mem_union,mem_singleton,notMem_empty] at a b <;> grind only

end DoubleStar
end EFL13M33Three.Outside.Regular.Leaf
