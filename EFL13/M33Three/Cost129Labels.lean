module
public import EFL13.M33Three.Cost129Patterns
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost129
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

theorem number (d : Data Q) (ns hs : List (Fin 13)) (len : ns.length = 4) (hlen : hs.length = 5)
    (n : ns.toFinset = normal Q) (m : hs.toFinset = low Q 4)
    (hx : x ∈ low Q 2) (hy : y ∈ low Q 2) (ne : x ≠ y) :
    ∃ σ : Equiv.Perm (Fin 13), ns.map σ = [0,1,2,3] ∧ hs.map σ = [4,5,6,7,8] ∧ σ x = 9 ∧ σ y = 10 := by
  have nn : ns.Nodup := (Multiset.toFinset_card_eq_card_iff_nodup (m:=(ns : Multiset (Fin 13)))).mp
    (by change ns.toFinset.card = ns.length; rw [n,len,d.sizes.2.1])
  have nh : hs.Nodup := (Multiset.toFinset_card_eq_card_iff_nodup (m:=(hs : Multiset (Fin 13)))).mp
    (by change hs.toFinset.card = hs.length; rw [m,hlen,d.sizes.2.2])
  have nor (p) (hp : p ∈ ns) : degree Q p = 3 :=
    (mem_filter.mp (show p ∈ normal Q by rw [← n]; exact List.mem_toFinset.mpr hp)).2
  have hi (p) (hp : p ∈ hs) : degree Q p = 4 :=
    (mem_filter.mp (show p ∈ low Q 4 by rw [← m]; exact List.mem_toFinset.mpr hp)).2
  have out (p) (hp : p ∈ low Q 2) : p ∉ ns ++ hs := by
    have := (mem_filter.mp hp).2
    intro mem
    rcases List.mem_append.mp mem with v|v
    · have := nor p v; omega
    have := hi p v; omega
  have sep : ns.Disjoint hs := by
    intro p pn ph
    have := nor p pn
    have := hi p ph
    omega
  have both : (ns ++ hs).Nodup := List.nodup_append.mpr ⟨nn,nh,fun a ma b mb eq => sep ma (eq.symm ▸ mb)⟩
  have all : (x::y::(ns ++ hs)).Nodup := by
    rw [List.nodup_cons,List.nodup_cons,List.mem_cons]
    exact ⟨not_or.mpr ⟨ne,out x hx⟩,out y hy,both⟩
  obtain ⟨σ,eq⟩ := Zero.name_list _ [9,10,0,1,2,3,4,5,6,7,8] all (by decide)
    (by simp [len,hlen])
  simp only [List.map_cons,List.map_append,List.cons.injEq] at eq
  have ss := congrArg (List.take 4) eq.2.2
  have tt := congrArg (List.drop 4) eq.2.2
  have l : (ns.map σ).length = 4 := by simp [len]
  rw [← l,List.take_left] at ss
  rw [← l,List.drop_left] at tt
  rw [l] at ss tt
  exact ⟨σ,ss,tt,eq.1,eq.2.1⟩
end EFL13M33Three.Outside.Regular.Cost129
