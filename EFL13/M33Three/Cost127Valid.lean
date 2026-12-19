module
public import EFL13.M33Three.Cost127Keys
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost127
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1300000 in
theorem Frame.valid (f : Frame Q) (d : Data Q) : f.key.Valid := by
  let R := Q.image (fun L => L.map f.σ.toEmbedding)
  have lin : Linear R := by
    intro A ha B hb ne
    obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hb
    rw [← map_inter,card_map]
    exact d.lin _ hx _ hy (fun eq => ne (eq ▸ rfl))
  have hit {A : Line} (m : A ∈ tri Q) : A.map f.σ.toEmbedding ∈ R :=
    mem_image.mpr ⟨A,(mem_filter.mp m).1,rfl⟩
  have nn := f.nn
  have nh := f.nh
  have nl := f.nl
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at nn nh nl
  obtain ⟨ei,ej,ek,_⟩ := nn
  obtain ⟨ea,eb,ec,er,et,_⟩ := nh
  obtain ⟨ex,ey,ev,ew,ez,_⟩ := nl
  have he (p) (hp : p ∈ low Q 4) : high (f.σ p) := by
    simp only [← f.hs,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with e|e|e|e|e <;> simp only [e,ea,eb,ec,er,et,high] <;> decide
  refine valid_of_lines lin f.key ?_ (he _ f.hp) (he _ f.hq) (he _ f.hS) (he _ f.hf)
    (he _ f.hg) (he _ f.hh) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rcases f.alt with a|a <;> simp [key,a,er,et]
  · have no : f.l ≠ f.x ∧ f.l ≠ f.y := by
      have m := (mem_filter.mp f.kl).1
      have kx : f.k ≠ f.x := by grind
      have ky : f.k ≠ f.y := by grind
      have ka : f.k ≠ f.a := by grind
      have kb : f.k ≠ f.b := by grind
      have kc : f.k ≠ f.c := by grind
      have kr : f.k ≠ f.r := by grind
      have ku : f.k ≠ f.u := by rcases f.alt with a|a <;> grind
      have lead : f.k ∈ ({f.k,f.h,f.l} : Line) := by simp
      constructor
      · intro e
        have g : ({f.k,f.h,f.l} : Line) ∈ atPt (tri Q) f.x := mem_filter.mpr ⟨m,by simp [e]⟩
        rw [f.first,mem_insert,mem_singleton] at g
        rcases g with g|g <;> rw [g] at lead <;> simp [kx,ka,kb,kc,kr] at lead
      intro e
      have g : ({f.k,f.h,f.l} : Line) ∈ atPt (tri Q) f.y := mem_filter.mpr ⟨m,by simp [e]⟩
      rw [f.second,mem_insert,mem_singleton] at g
      rcases g with g|g <;> rw [g] at lead <;> simp [ky,ka,kb,kc,ku] at lead
    have l := f.ll
    simp only [← f.ls,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with e|e|e|e|e
    · exact (no.1 e).elim
    · exact (no.2 e).elim
    all_goals simp [key,e,ev,ew,ez]
  · simpa only [key,map_insert,map_singleton,Equiv.coe_toEmbedding,ei,ej] using hit (mem_filter.mp f.ij).1
  · simpa only [key,map_insert,map_singleton,Equiv.coe_toEmbedding,ei,ek] using hit (mem_filter.mp f.ik).1
  · simpa only [key,map_insert,map_singleton,Equiv.coe_toEmbedding,ej,ek] using hit (mem_filter.mp f.jk).1
  · simpa only [key,map_insert,map_singleton,Equiv.coe_toEmbedding,ei,ev,pair_comm (f.σ f.f) 10] using hit (mem_filter.mp f.iv).1
  · simpa only [key,map_insert,map_singleton,Equiv.coe_toEmbedding,ej,ew,pair_comm (f.σ f.g) 11] using hit (mem_filter.mp f.jw).1
  · simpa only [key,map_insert,map_singleton,Equiv.coe_toEmbedding,ek,pair_comm (f.σ f.h) (f.σ f.l)] using hit (mem_filter.mp f.kl).1

theorem reduce (d : Data Q) (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    (finite : ∀ k : Key, k.Valid → k.Routed) : Colorable Q :=
  colour_of_dispatch d sizes (fun f => f.route (finite _ (f.valid d)))
end EFL13M33Three.Outside.Regular.Cost127
