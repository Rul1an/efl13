module
public import EFL13.M33Three.NineLink
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset BKW
open EFL13RankSixCatalogue EFL13M33Stars Outside Seven

theorem colour445 {Q : Family} (lin : Linear Q) (t : count Q 3 = 13)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    {a b c : Fin 13} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {T : Line} (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (da : degree Q a = 5) (db : degree Q b = 4) (dc : degree Q c = 4) :
    Colorable Q := by
  obtain ⟨s,σ,fix,move,n,d,first,fill,both⟩ := atlas lin t ab ac bc eq ht da db dc
  have rep := all_rep lin sz cap ab ac eq ht fix move first fill
  have side := side_three lin sz cap ab ac eq ht fix move fill
  obtain ⟨r,t,u,h,bgood⟩ := side b (by simp) db
  obtain ⟨x,y,z,j,cgood⟩ := side c (by simp) dc
  obtain ⟨i,_,geo,rb,rc⟩ := both r t u x y z h j
  apply projection lin sz cap ab ac bc eq ht da db dc (fun L => shade d i (L.map σ.toEmbedding))
  · intro L hl
    have e := rep L hl
    change (shade d i (project σ b c L)).val < 9
    rw [shade_val geo e]
    exact geo.1 _ (pick_spec e).1
  · intro L l M m ne hit
    obtain ⟨P,p,rfl⟩ := mem_image.mp l
    obtain ⟨R,q,rfl⟩ := mem_image.mp m
    obtain ⟨w,hw⟩ := hit
    obtain ⟨wp,wr⟩ := mem_inter.mp hw
    exact shade_ne geo (rep P p) (rep R q) (fun e => ne (map_injective σ.toEmbedding e))
      ⟨σ w,mem_inter.mpr ⟨mem_map_of_mem _ wp,mem_map_of_mem _ wr⟩⟩
  intro k hk
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl
  · exact bgood i geo rb
  exact cgood i geo rc
end EFL13M33Three.NineSplit
