module
public import EFL13.M33Three.ReciprocalTwoBatchLongNormalize
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint
open Finset LL Mono39 Walk8 Fork7 EFL13Completion
open EFL13Geometry (Family)
set_option maxHeartbeats 3200000
set_option autoImplicit false
variable {T A B : Family} {σ : Point ↪ Point}

def TailOK (T : Family) (R : Rows4) : Prop :=
  (Need T 3 (R 2) ∧ Need T 3 (R 3)) ∨ (Full T (R 2) ∧ R 3 = ∅)

def PairWins (T A B : Family) : Prop :=
  ∀ R : Rows4, R 0 = A → R 1 = B → TailOK T R → Win T R

theorem pairSwap (h : PairWins T B A) : PairWins T A B := by
  intro R ha hb tail
  let e := Equiv.swap (0 : Fin 4) 1
  have two : e 2 = 2 := by decide
  have three : e 3 = 3 := by decide
  obtain ⟨τ,f,u,b,py,pt,w,l,all⟩ := h (fun i => R (e i))
    (by change R (e 0) = B; rw [show e 0 = 1 by decide,hb])
    (by change R (e 1) = A; rw [show e 1 = 0 by decide,ha])
    (by simpa only [TailOK,two,three] using tail)
  refine ⟨τ,f,u,b,py,pt,w,l,?_⟩
  intro i
  simpa only [Equiv.apply_symm_apply] using all (e.symm i)

theorem pairMove (y : firstNine.map σ = firstNine) (t : send σ T = T)
    (h : PairWins T (send σ A) (send σ B)) : PairWins T A B := by
  intro R ha hb tail
  have fullMap {C : Family} (c : Full T C) : Full T (send σ C) := by
    refine ⟨y ▸ c.1.sendTo σ,?_,(send_size σ C).trans c.2.2⟩
    intro M hm
    obtain ⟨N,hn,rfl⟩ := mem_image.mp hm
    have v := inNet_send σ (c.2.1 hn)
    rwa [y,t] at v
  have rest : TailOK T (fun i => send σ (R i)) := by
    rcases tail with ⟨c,d⟩|⟨c,d⟩
    · exact Or.inl ⟨needMap y t c,needMap y t d⟩
    exact Or.inr ⟨fullMap c,by simp [d,send]⟩
  obtain ⟨τ,f,u,b,py,pt,w,l,all⟩ := h (fun i => send σ (R i))
    (congrArg (send σ) ha) (congrArg (send σ) hb) rest
  refine ⟨σ.trans τ,f,u,b,?_,?_,w,l,?_⟩
  · rw [← map_map,y,py]
  · have eq : send (σ.trans τ) T = send τ (send σ T) := by
      simp only [send,image_image,Function.comp_def,map_map]
    rw [eq,t,pt]
  intro i
  simpa only [map_map] using pullFits (all i)

def PairBank (T : Family) := ∀ A, Need T 4 A → ∀ B, Need T 4 B → PairWins T A B

theorem pairTable (h : PairBank T) : Table T := by
  intro R row sub sizing
  exact h _ ⟨row 0,sub 0,sizing 0⟩ _ ⟨row 1,sub 1,sizing 1⟩ R rfl rfl
    (Or.inl ⟨⟨row _,sub _,sizing 2⟩,⟨row _,sub _,sizing 3⟩⟩)

theorem pairOfBank (h : Bank T) : PairBank T := by
  intro A a B b R e f tail
  subst A B
  exact win h R a b tail

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint
