module
public import EFL13.M33Three.ZeroFrame
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Zero
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T F : Line} {x y h : Fin 13}

theorem name_list (xs ys : List (Fin 13)) (nx : xs.Nodup) (ny : ys.Nodup)
    (len : xs.length = ys.length) :
    ∃ σ : Equiv.Perm (Fin 13), xs.map σ = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨Equiv.refl _,rfl⟩
    | cons => simp at len
  | cons p ps ih =>
    cases ys with
    | nil => simp at len
    | cons q qs =>
      obtain ⟨pout,np⟩ := List.nodup_cons.mp nx
      obtain ⟨qout,nq⟩ := List.nodup_cons.mp ny
      obtain ⟨σ,eq⟩ := ih qs np nq (by simpa using len)
      let τ := σ.trans (Equiv.swap (σ p) q)
      have same : ps.map τ = ps.map σ := by
        apply List.map_congr_left
        intro x hx
        have xp : σ x ≠ σ p := fun e => pout (σ.injective e ▸ hx)
        have xq : σ x ≠ q := by
          intro e
          apply qout
          rw [← eq]
          exact List.mem_map.mpr ⟨x,hx,e⟩
        exact Equiv.swap_apply_of_ne_of_ne xp xq
      refine ⟨τ,?_⟩
      rw [List.map_cons,same,eq]
      simp [τ]

theorem name_normal (g : Frame Q F) (ns : List (Fin 13)) (len : ns.length = 9)
    (full : ns.toFinset = normal Q) (h i j : Fin 13) (hi : h ≠ i) (hj : h ≠ j) (ij : i ≠ j)
    (hh : h ∈ low Q 4) (ih : i ∈ low Q 4) (jh : j ∈ low Q 4) :
    ∃ σ : Equiv.Perm (Fin 13), ns.map σ = [0,1,2,3,4,5,6,7,8] ∧ σ h = 9 ∧ σ i = 10 ∧ σ j = 11 := by
  have nodup : ns.Nodup := (Multiset.toFinset_card_eq_card_iff_nodup (m:=(ns : Multiset (Fin 13)))).mp
    (by change ns.toFinset.card = ns.length; rw [full,len,g.toData.sizes.2.2.2.1])
  have out (p) (hp : p ∈ low Q 4) : p ∉ ns := by
    intro m
    have := (mem_filter.mp hp).2
    have := (mem_filter.mp (show p ∈ normal Q by rw [← full]; exact List.mem_toFinset.mpr m)).2
    omega
  have all : (h::i::j::ns).Nodup := by simp [hi,hj,ij,out h hh,out i ih,out j jh,nodup]
  obtain ⟨σ,eq⟩ := name_list (h::i::j::ns) [9,10,11,0,1,2,3,4,5,6,7,8] all (by decide)
    (by simp [len])
  simp only [List.map_cons,List.cons.injEq] at eq
  exact ⟨σ,eq.2.2.2,eq.1,eq.2.1,eq.2.2.1⟩
end EFL13M33Three.Outside.Regular.Zero
