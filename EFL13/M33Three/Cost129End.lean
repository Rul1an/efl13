module
public import EFL13.M33Three.Cost129Labels
public import EFL13.M33Three.Cost129Transfer
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost129
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

open EFLMask

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1300000 in
theorem colour (d : Data Q) (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3) : Colorable Q := by
  obtain ⟨x,y,z,ne,_,_,e⟩ := card_eq_three.mp d.sizes.1
  have hx : x ∈ low Q 2 := by simp [e]
  have hy : y ∈ low Q 2 := by simp [e]
  obtain ⟨h,hh,i,j,k,l,ns,ta,tb⟩ := high_spokes d
  obtain ⟨a,b,c,r,t,u,hs,fx,fy,alt⟩ := patterns d hx hy ne
  have layout : Layout Q {h,i,j} {h,k,l} {x,a,b} {x,c,r} {y,a,c} {y,b,u} x y :=
    ⟨d,ta,tb,fx,fy⟩
  obtain ⟨σ,en,eh,ex,ey⟩ := number d _ _ rfl rfl ns hs hx hy ne
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at en eh
  obtain ⟨ei,ej,ek,el,_⟩ := en
  obtain ⟨ea,eb,ec,er,et,_⟩ := eh
  let p := mask (({h,i,j} : Line).map σ.toEmbedding)
  let q := mask (({h,k,l} : Line).map σ.toEmbedding)
  let v := mask (({y,b,u} : Line).map σ.toEmbedding)
  have last : v = 1184 ∨ v = 1312 := by
    rcases alt with e|e <;>
      simp only [v,e,map_insert,map_singleton,Equiv.coe_toEmbedding,ey,eb,er,et] <;> decide +kernel
  have kind : Kind p q := by
    rw [← hs,List.mem_toFinset] at hh
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with e|e|e|e|e <;>
      simp only [p,q,e,map_insert,map_singleton,Equiv.coe_toEmbedding,ei,ej,ek,el,ea,eb,ec,er,et,Kind] <;>
      decide +kernel
  apply transfer layout σ sizes kind last
  all_goals
    simp only [← ns,← hs,List.toFinset_cons,List.toFinset_nil,map_insert,map_singleton,map_empty,
      Equiv.coe_toEmbedding,ei,ej,ek,el,ea,eb,ec,er,et,ex,ey,p,q,v]
  all_goals decide +kernel
end EFL13M33Three.Outside.Regular.Cost129
