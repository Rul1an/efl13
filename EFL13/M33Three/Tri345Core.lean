module
public import EFL13.M33Three.Tri345Atlas
public import EFL13.M33Three.Tri345Sides
public import EFL13.M33Three.Tri345Blank
@[expose] public section
namespace EFL13M33Three.Tri345
open EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside EFL13RankSixCatalogue EFL13M33Stars
theorem core345 {Q : Family} (lin : Linear Q) (t : count Q 3 = 13)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    {a b c : Fin 13} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {T : Line} (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (da : degree Q a = 5) (db : degree Q b = 4) (dc : degree Q c = 3) :
    ∃ (f : Line → Fin 13) (k : Fin 13), (∀ L ∈ core Q T, (f L).val < 9) ∧
      Proper (core Q T) f ∧ k.val < 9 ∧ ∀ L ∈ core Q T, (L ∩ T).Nonempty → f L ≠ k := by
  obtain ⟨s,σ,fix,move,n,d,first,fill,pin,both⟩ := atlas345 lin t ab ac bc eq ht da db dc
  have rep := rep7 lin sz cap ab ac eq ht fix move first fill
  have side := pack7 lin sz cap ab ac eq ht fix move fill pin
  obtain ⟨sb,pb⟩ := side b (by simp)
  obtain ⟨sc,pc⟩ := side c (by simp)
  obtain ⟨r,v,u,h,goodB⟩ := triple pb (by omega)
  obtain ⟨x,hx,y,hy,goodC⟩ := doubleRow pc (by omega)
  obtain ⟨i,_,geo,lowA,rb,rc,bok,cok⟩ := both r v u x y h hx hy
  obtain ⟨k,lo,hi,kr,kv,ku,kx,ky⟩ := blank bok cok
  have B := goodB i geo rb k kr kv ku
  have C := goodC i geo rc k kx ky
  refine ⟨fun L => shade d i (project σ b c L),k,?_,?_,hi,?_⟩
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
    · rw [h];exact B.2
    rw [h];exact C.2
  intro L l hit
  obtain ⟨w,hw⟩ := hit
  obtain ⟨wl,wt⟩ := mem_inter.mp hw
  simp only [eq,mem_insert,mem_singleton] at wt
  rcases wt with h|h|h
  · subst w
    have e := rep L l
    obtain ⟨m,ex⟩ := pick_spec e
    have ha : σ a ∈ line (pickCol d (project σ b c L)).1 := by
      rw [ex]
      exact mem_map_of_mem _ (mem_sdiff.mpr ⟨wl,by simp [ab,ac]⟩)
    rw [fix.1] at ha
    have bound := lowA _ m (mem_line.mp ha)
    intro same
    have val := congrArg Fin.val same
    rw [shade_val geo e] at val
    omega
  · exact B.1 _ (mem_filter.mpr ⟨l,h ▸ wl⟩)
  exact C.1 _ (mem_filter.mpr ⟨l,h ▸ wl⟩)
end EFL13M33Three.Tri345
