module
public import EFL13.M33Three.Cost127Dispatch
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost127
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

open EFLMask

abbrev Point := Fin 13
structure Key where
  e : Point
  a : Point
  b : Point
  c : Point
  i : Point
  j : Point
  h : Point
  l : Point

def Frame.key (f : Frame Q) : Key :=
  ⟨f.σ f.u, f.σ f.p, f.σ f.q, f.σ f.s, f.σ f.f, f.σ f.g, f.σ f.h, f.σ f.l⟩

def Key.list (k : Key) (extra : Bool) (ρ : Point → Point) : List Nat :=
  let tr (a b c : Point) := mask ({ρ a,ρ b,ρ c} : Line)
  [tr 0 1 k.a,tr 0 2 k.b,tr 1 2 k.c,tr 3 4 8,tr 5 6 8,tr 3 5 9,tr 4 k.e 9,
   tr 0 k.i 10,tr 1 k.j 11] ++ if extra then [tr 2 k.h k.l] else []

def Key.Routed (k : Key) : Prop :=
  ∃ (extra : Bool) (ρ : Equiv.Perm Point) (b : List Nat),
    mask ({ρ 0,ρ 1,ρ 2} : Line) = 7 ∧
    mask ({ρ 3,ρ 4,ρ 5,ρ 6,ρ 7} : Line) = 248 ∧
    mask ({ρ 8,ρ 9} : Line) = 768 ∧ mask ({ρ 2} : Line) = 4 ∧
    b ∈ book ∧ (k.list extra ρ).length = b.length ∧
    ∀ i, i ∈ k.list extra ρ ↔ i ∈ b

set_option linter.unusedSimpArgs false in
theorem Frame.route (f : Frame Q) (ok : f.key.Routed) : Dispatch Q f := by
  obtain ⟨extra,ρ,b,n,h,l,t,m,sz,same⟩ := ok
  have nn := f.nn
  have nh := f.nh
  have nl := f.nl
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at nn nh nl
  obtain ⟨ei,ej,ek,_⟩ := nn
  obtain ⟨ea,eb,ec,er,et,_⟩ := nh
  obtain ⟨ex,ey,ev,ew,ez,_⟩ := nl
  have eq : f.masks extra (f.σ.trans ρ) = f.key.list extra ρ := by
    have rot (a b c : Point) : ({a,b,c} : Line) = {b,c,a} := by ext; simp; tauto
    cases extra <;>
      simp only [masks,base,core,List.map_append,List.map_cons,List.map_nil,Key.list,key,
        map_insert,map_singleton,Equiv.coe_toEmbedding,Equiv.trans_apply,ei,ej,ek,ea,eb,ec,er,
        et,ex,ey,ev,ew,Bool.false_eq_true,ite_false,ite_true] <;>
      rw [rot (ρ 8) (ρ 3),rot (ρ 8) (ρ 5),rot (ρ 9) (ρ 3),rot (ρ 9) (ρ 4)]
  refine ⟨extra,f.σ.trans ρ,b,?_,?_,?_,?_,m,eq.symm ▸ sz,?_⟩
  all_goals
    simp only [← f.ns,← f.hs,List.toFinset_cons,List.toFinset_nil,map_insert,map_singleton,
      map_empty,Equiv.coe_toEmbedding,Equiv.trans_apply,ei,ej,ek,ea,eb,ec,er,et,ex,ey,eq]
  all_goals first | exact n | exact h | exact l | exact t | exact same
end EFL13M33Three.Outside.Regular.Cost127
