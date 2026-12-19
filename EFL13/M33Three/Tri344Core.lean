module
public import EFL13.M33Three.Tri344Norm
public import EFL13.M33Three.Tri344Layer7
public import EFL13.M33Three.Tri345Sides
public import EFL13.M33Three.Tri345Supply
@[expose] public section
namespace EFL13M33Three.Tri344
open EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside NineSplit.Rise344 EFL13RankSixCatalogue EFL13M33Stars
theorem core344 (cat : ∀ s ∈ layer7, Catalogue7 s)
    {Q : Family} (lin : Linear Q) (t : count Q 3 = 13)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    {a b c : Fin 13} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {T : Line} (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (da : degree Q a = 4) (db : degree Q b = 4) (dc : degree Q c = 3) :
    ∃ f : Line → Fin 13, (∀ L ∈ core Q T, (f L).val < 9) ∧ Proper (core Q T) f := by
  obtain ⟨s,hs,σ,fix,move⟩ := norm344 layerOK7 lin t ab ac bc eq ht da db dc
  obtain ⟨n,d,first,fill,pin,both⟩ := cat s hs
  have rep := Tri345.rep7 lin sz cap ab ac eq ht fix move first fill
  have side := Tri345.pack7 lin sz cap ab ac eq ht fix move fill pin
  obtain ⟨sb,pb⟩ := side b (by simp)
  obtain ⟨sc,pc⟩ := side c (by simp)
  obtain ⟨r,v,u,h,goodB⟩ := Tri345.triple pb (by omega)
  obtain ⟨x,hx,y,hy,goodC⟩ := Tri345.doubleRow pc (by omega)
  obtain ⟨i,_,geo,rb,rc⟩ := both r v u x y h hx hy
  have B := goodB i geo rb
  have C := goodC i geo rc
  have not12 (z) (e : z ∈ d.drop 7) : (12 : Fin 13).val ≠ atRow z.2 i := by
    have := geo.1 _ (List.mem_of_mem_drop e)
    change 12 ≠ _
    omega
  have B' := B 12 (not12 _ h.first) (not12 _ (List.mem_filter.mp h.next).1)
    (not12 _ (List.mem_filter.mp (List.mem_filter.mp h.last).1).1)
  have C' := C 12 (not12 _ hx) (not12 _ (List.mem_filter.mp hy).1)
  refine ⟨fun L => shade d i (project σ b c L),?_,?_⟩
  · intro L hl
    have e := rep L hl
    rw [shade_val geo e]
    exact geo.1 _ (pick_spec e).1
  · apply lift_core lin sz eq ht (fun L => shade d i (L.map σ.toEmbedding))
    · intro L l M m ne hit
      obtain ⟨P,p,rfl⟩ := mem_image.mp l
      obtain ⟨R,q,rfl⟩ := mem_image.mp m
      obtain ⟨w,hw⟩ := hit
      obtain ⟨wp,wr⟩ := mem_inter.mp hw
      exact shade_ne geo (rep P p) (rep R q) (fun e => ne (map_injective σ.toEmbedding e))
        ⟨σ w,mem_inter.mpr ⟨mem_map_of_mem _ wp,mem_map_of_mem _ wr⟩⟩
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with h|h
    · rw [h];exact B'.2
    rw [h];exact C'.2
end EFL13M33Three.Tri344
