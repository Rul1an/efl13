module
public import EFL13.M33Three.ReserveSupply
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Reserve
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}

structure Seat (Q : Family) (T : Line) (u v : Fin 13) : Prop where
  ht : T ∈ tri Q
  clean : Clean Q T
  ok : Six ((tri Q).erase T)
  ut : u ∈ T
  vt : v ∈ T
  du : degree Q u = 3
  dv : degree Q v = 3
  uv : u ≠ v
  only : ∀ p ∈ T, degree Q p = 3 → p = u ∨ p = v
  any : ∀ p ∈ low Q 2, u ∈ helpers Q p
  someLow : ∃ y ∈ low Q 2, v ∈ helpers Q y

theorem seat (lin : Linear Q) (t : count Q 3 = 13) (hard : Hard Q) :
    ∃ T u v, Seat Q T u v := by
  obtain ⟨b,_,absent,S,sub,crit,_,_,same⟩ := hard.1
  obtain ⟨h,hh⟩ := card_pos.mp (show 0 < (high Q).card by rw [b.fours]; decide)
  obtain ⟨T,_,_,a,_⟩ := two_only lin b hh
  have ht := a.1
  have th := a.2.1
  have ok := Plane.remove lin t b absent ht h hh th
  have clean : Clean Q T := by
    intro p pt
    by_contra! no
    have := b.lower p
    have hp : p ∈ low Q 2 := mem_filter.mpr ⟨mem_univ _,by omega⟩
    exact excludes lin b sub crit same (small_low lin b sub crit hard hp) hh a pt
  have normalPt (p) (hp : p ∈ T.erase h) : degree Q p = 3 := by
    obtain ⟨ne,pt⟩ := mem_erase.mp hp
    apply le_antisymm _ (clean p pt)
    by_contra! ge
    exact ne (a.2.2 _ pt (mem_filter.mpr ⟨mem_univ _,ge⟩))
  have make (u v) (uv : u ≠ v) (shape : T.erase h = {u,v})
      (su : degree S u = 3) (sv : 2 ≤ degree S v) : Seat Q T u v := by
    have hu : u ∈ T.erase h := by rw [shape]; simp
    have hv : v ∈ T.erase h := by rw [shape]; simp
    have du := normalPt u hu
    have dv := normalPt v hv
    have choices := supply lin b sub crit hard du dv su sv
    refine ⟨ht,clean,ok,(mem_erase.mp hu).2,(mem_erase.mp hv).2,du,dv,uv,?_,choices.1,choices.2⟩
    intro p pt dp
    have := (mem_filter.mp hh).2
    have pm : p ∈ T.erase h := mem_erase.mpr ⟨by grind,pt⟩
    rwa [shape,mem_insert,mem_singleton] at pm
  obtain ⟨u,v,uv,eq⟩ := card_eq_two.mp
    (show (T.erase h).card = 2 by rw [card_erase_of_mem th,(mem_filter.mp ht).2])
  have hu : u ∈ T.erase h := by rw [eq]; simp
  have hv : v ∈ T.erase h := by rw [eq]; simp
  have su := (deg_mono sub u).trans (normalPt u hu).le
  have sv := (deg_mono sub v).trans (normalPt v hv).le
  have := score lin sub crit (Plane.retained b sub same ht h hh th)
    (mem_erase.mp hu).2 (mem_erase.mp hv).2 uv (fun p => (deg_mono sub p).trans (b.upper p))
  by_cases d : degree S u = 3
  · exact ⟨T,u,v,make u v uv eq d (by omega)⟩
  exact ⟨T,v,u,make v u uv.symm (by rw [eq,pair_comm]) (by omega) (by omega)⟩
end EFL13M33Three.Outside.Regular.Reserve
