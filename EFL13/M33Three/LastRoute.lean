module
public import EFL13.M33Three.LastHelpers
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Last
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve FlatCut
variable {Q S : Family} {T A B : Line} {x y a b p q u v w z : Fin 13}
structure Route (Q : Family) (T : Line) (x y a b u v w : Fin 13) : Prop extends Frame Q T x y a b where
  du : degree Q u = 3
  dv : degree Q v = 3
  dw : degree Q w = 3
  ua : u ≠ a
  ub : u ≠ b
  va : v ≠ a
  vb : v ≠ b
  wa : w ≠ a
  wb : w ≠ b
  uv : u ≠ v
  uw : u ≠ w
  vw : v ≠ w
  xu : ({x,u} : Line) ∈ pairs Q
  yv : ({y,v} : Line) ∈ pairs Q
  fork : (({y,x} : Line) ∈ pairs Q ∧ ({b,w} : Line) ∈ pairs Q) ∨
    (({y,b} : Line) ∈ pairs Q ∧ ({x,w} : Line) ∈ pairs Q)

theorem Frame.route (s : Frame Q T x y a b) (d : Data Q) (f : Level Q) (cov : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 3) : ∃ u v w, Route Q T x y a b u v w := by
  have mx := count_pool d f x a b (s.dx.le.trans (by decide))
  have my := count_pool d f y a b s.dy.le
  rw [s.dx] at mx
  rw [s.dy] at my
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (pool Q y a b).card by omega)
  obtain ⟨dv,va,vb,yv⟩ := helper d cov cap hv
  obtain ⟨p,hp,pick⟩ : ∃ p, 2 ≤ (pool Q p a b).card ∧
      (({y,x} : Line) ∈ pairs Q ∧ p = b ∨ ({y,b} : Line) ∈ pairs Q ∧ p = x) := by
    rcases s.alt with pair|pair
    · exact ⟨b,s.pool_b d f,.inl ⟨pair,rfl⟩⟩
    exact ⟨x,by omega,.inr ⟨pair,rfl⟩⟩
  obtain ⟨w,hw,wo⟩ := exists_mem_notMem_of_card_lt_card
    (show ({v} : Line).card < (pool Q p a b).card by rw [card_singleton]; omega)
  obtain ⟨dw,wa,wb,pw⟩ := helper d cov cap hw
  have vw : v ≠ w := fun e => wo (mem_singleton.mpr e.symm)
  obtain ⟨u,hu,uo⟩ := exists_mem_notMem_of_card_lt_card
    (show ({v,w} : Line).card < (pool Q x a b).card by rw [card_pair vw]; omega)
  obtain ⟨du,ua,ub,xu⟩ := helper d cov cap hu
  simp only [mem_insert,mem_singleton,not_or] at uo
  refine ⟨u,v,w,s,du,dv,dw,ua,ub,va,vb,wa,wb,uo.1,uo.2,vw,xu,yv,?_⟩
  rcases pick with ⟨m,rfl⟩|⟨m,rfl⟩
  · exact .inl ⟨m,pw⟩
  exact .inr ⟨m,pw⟩
end EFL13M33Three.Outside.Regular.Last
