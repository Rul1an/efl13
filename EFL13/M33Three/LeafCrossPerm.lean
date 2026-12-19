module
public import EFL13.M33Three.LeafCrossProfile
public import EFL13.M33Three.LeafCrossWinners
@[expose] public section

namespace EFL13M33Three.Cross.Norm
open Finset EFL13Geometry
variable {A B C D : Line} {x y z : P}

theorem fiber {f g : P → Kind} (h : ∀ i, pop f i = pop g i) :
    ∃ e : Equiv.Perm P, ∀ x, g (e x) = f x := by
  have count (z : Kind) : Fintype.card {x // f x = z} = Fintype.card {x // g x = z} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact h z
  let e := fun z => Fintype.equivOfCardEq (count z)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

theorem pin {f g : P → Kind} (e : Equiv.Perm P) (h : ∀ p, g (e p) = f p)
    (u v : P) (m : g v = f u) :
    ∃ d : Equiv.Perm P, (∀ p, g (d p) = f p) ∧ d u = v ∧
      ∀ p, p ≠ u → e p ≠ v → d p = e p := by
  refine ⟨e.trans (Equiv.swap (e u) v),?_,Equiv.swap_apply_left _ _,?_⟩
  · intro p
    change g (Equiv.swap (e u) v (e p)) = f p
    by_cases pa : p = u
    · subst p
      rw [Equiv.swap_apply_left,m]
    by_cases pb : e p = v
    · rw [pb,Equiv.swap_apply_right,h,←m,←pb,h]
    rw [Equiv.swap_apply_of_ne_of_ne (e.injective.ne pa) pb,h]
  · exact fun _ a b => Equiv.swap_apply_of_ne_of_ne (e.injective.ne a) b

theorem pinThree {f g : P → Kind} (h : ∀ i, pop f i = pop g i)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a : g 11 = f x) (b : g 12 = f y) (c : g 10 = f z) :
    ∃ e : Equiv.Perm P, (∀ p, g (e p) = f p) ∧ e x = 11 ∧ e y = 12 ∧ e z = 10 := by
  obtain ⟨i,u⟩ := fiber h
  obtain ⟨j,v,p,_⟩ := pin i u x 11 a
  obtain ⟨k,w,q,r⟩ := pin j v y 12 b
  have t := (r x xy (by rw [p];decide)).trans p
  obtain ⟨e,d,c',l⟩ := pin k w z 10 c
  exact ⟨e,d,(l x xz (by rw [t];decide)).trans t,(l y yz (by rw [q];decide)).trans q,c'⟩

def paintType (w : Target) (p : P) := w.kind p.val

theorem pop_eq (w : Target) (k : Kind) : pop (paintType w) k = w.pop k := by
  unfold pop Target.pop
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range),
      ← Finset.card_map Fin.valEmbedding]
  apply congrArg Finset.card
  ext i
  simp only [mem_map,mem_filter,mem_univ,true_and,List.mem_toFinset,List.mem_filter,
    List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨p,h,rfl⟩
    exact ⟨p.isLt,h⟩
  · rintro ⟨hi,h⟩
    exact ⟨⟨i,hi⟩,h,rfl⟩

end EFL13M33Three.Cross.Norm
