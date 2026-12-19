module
public import EFL13.M33Three.TriFiveSides
public import EFL13.M33Three.Tri345Supply
@[expose] public section
namespace EFL13M33Three.TriFive
open EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside EFL13RankSixCatalogue EFL13M33Stars
theorem coreFive {layer : Seven.Layer} (nf : NF 4 4 layer) (cat : ∀ s ∈ layer, Catalogue8 s)
    {Q : Family} (lin : Linear Q) (t : count Q 3 = 13)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    {a b c : Fin 13} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {T : Line} (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (da : degree Q a = 5) (sm : degree Q b + degree Q c = 6)
    (db : 3 ≤ degree Q b) (dc : 2 ≤ degree Q c) :
    ∃ f : Line → Fin 13, (∀ L ∈ core Q T, (f L).val < 9) ∧ Proper (core Q T) f := by
  obtain ⟨s,hs,σ,fix,move⟩ := normFive nf lin t ab ac bc eq ht da sm
  obtain ⟨n,d,first,fill,pin,both⟩ := cat s hs
  have rep := rep8 lin sz cap ab ac eq ht fix move first fill
  have side := pack8 lin sz cap ab ac eq ht fix move fill pin

  obtain ⟨sb,pb,tb⟩ := side b (by simp)
  obtain ⟨sc,pc,tc⟩ := side c (by simp)
  obtain ⟨i,geo,B,C⟩ := select8 pb tb pc tc both (by omega) (by omega) (by omega)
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
    · rw [h];exact B
    rw [h];exact C
end EFL13M33Three.TriFive
