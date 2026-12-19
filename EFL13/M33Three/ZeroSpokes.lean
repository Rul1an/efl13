module
public import EFL13.M33Three.ZeroSkip
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Zero
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T F : Line} {x y h : Fin 13}

variable {i j z p q w : Fin 13}

theorem split_line (ht : T ∈ tri Q) (th : h ∈ T) (w : Fin 13) :
    ∃ r s, T = {h,r,s} ∧ (w ∈ T → w ≠ h → w = r) := by
  obtain ⟨r,s,_,eq⟩ := card_eq_two.mp
    (show (T.erase h).card = 2 by rw [card_erase_of_mem th,(mem_filter.mp ht).2])
  have shape : T = {h,r,s} := by rw [← eq,insert_erase th]
  by_cases ws : w = s
  · exact ⟨s,r,by rw [shape,pair_comm r s],fun _ _ => ws⟩
  refine ⟨r,s,shape,?_⟩
  intro wt ne
  simp only [shape,mem_insert,mem_singleton] at wt
  tauto

theorem remaining_two {A B : Line} (hh : h ∈ low Q 4)
    (at' : A ∈ tri Q) (ah : h ∈ A) (bt : B ∈ tri Q) (bh : h ∈ B) (ab : A ≠ B)
    (w : Fin 13) :
    ∃ r s t k, atPt (tri Q) h = {A,B,{h,r,s},{h,t,k}} ∧
      (w ≠ h → w ∈ ({h,r,s} : Line) ∨ w ∈ ({h,t,k} : Line) → w = r) := by
  let G := atPt (tri Q) h
  have ha : A ∈ G := mem_filter.mpr ⟨at',ah⟩
  have hb : B ∈ G.erase A := mem_erase.mpr ⟨ab.symm,mem_filter.mpr ⟨bt,bh⟩⟩
  have sz : G.card = 4 := (mem_filter.mp hh).2
  obtain ⟨C,D,_,eq⟩ := card_eq_two.mp (show ((G.erase A).erase B).card = 2 by
    rw [card_erase_of_mem hb,card_erase_of_mem ha,sz])
  have last : ∃ U V, ((G.erase A).erase B) = {U,V} ∧ (w ∈ V → w ∈ U) := by
    by_cases wd : w ∈ D
    · exact ⟨D,C,by rw [eq,pair_comm],fun _ => wd⟩
    exact ⟨C,D,eq,fun m => (wd m).elim⟩
  obtain ⟨U,V,shape,order⟩ := last
  have ug : U ∈ G := mem_of_mem_erase (mem_of_mem_erase (show U ∈ (G.erase A).erase B by simp [shape]))
  have vg : V ∈ G := mem_of_mem_erase (mem_of_mem_erase (show V ∈ (G.erase A).erase B by simp [shape]))
  obtain ⟨r,s,eu,first⟩ := split_line (mem_filter.mp ug).1 (mem_filter.mp ug).2 w
  obtain ⟨t,k,ev,_⟩ := split_line (mem_filter.mp vg).1 (mem_filter.mp vg).2 w
  refine ⟨r,s,t,k,?_,?_⟩
  · change G = _
    rw [← eu,← ev,← shape,insert_erase hb,insert_erase ha]
  intro ne hit
  rw [← eu,← ev] at hit
  exact first (hit.elim id order) ne

theorem spokes (g : Frame Q F) (a : Skip Q F h x) (fy : y ∈ F) (fz : z ∈ F)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (nw : w ∈ normal Q) (wf : w ∉ F) :
    ∃ p q r s t k, atPt (tri Q) h = {{h,y,p},{h,z,q},{h,r,s},{h,t,k}} ∧
      [x,y,z,p,q,r,s,t,k].toFinset = normal Q ∧ (w = p ∨ w = q ∨ w = r) := by
  obtain ⟨p,_,_,hp⟩ := a.partner g fy xy.symm
  obtain ⟨q,_,qf,hq⟩ := a.partner g fz xz.symm
  have dh := (mem_filter.mp a.high).2
  have dy := (mem_filter.mp (g.inside fy)).2
  have dw := (mem_filter.mp nw).2
  have wh : w ≠ h := by grind
  have ne : ({h,y,p} : Line) ≠ {h,z,q} := by
    intro eq
    have mem : y ∈ ({h,z,q} : Line) := eq ▸ (show y ∈ ({h,y,p} : Line) by simp)
    simp only [mem_insert,mem_singleton] at mem
    grind
  obtain ⟨r,s,t,k,eq,first⟩ := remaining_two a.high hp (by simp) hq (by simp) ne w
  let ns := [x,y,z,p,q,r,s,t,k]
  have cover (v) (nv : v ∈ normal Q) (vx : v ≠ x) :
      v ∈ ({h,y,p} : Line) ∨ v ∈ ({h,z,q} : Line) ∨ v ∈ ({h,r,s} : Line) ∨ v ∈ ({h,t,k} : Line) := by
    have vs : v ∈ support Q h := by
      by_contra no
      exact vx ((a.eq _ nv).mp no)
    obtain ⟨U,hu,vu⟩ := mem_biUnion.mp vs
    change U ∈ atPt (tri Q) h at hu
    change v ∈ U at vu
    rw [eq,mem_insert,mem_insert,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl <;> tauto
  have sub : normal Q ⊆ ns.toFinset := by
    intro v nv
    apply List.mem_toFinset.mpr
    by_cases vx : v = x
    · simp [ns,vx]
    have := (mem_filter.mp nv).2
    have vh : v ≠ h := by grind
    have alt := cover v nv vx
    simp only [mem_insert,mem_singleton,vh,false_or] at alt
    simp only [ns,List.mem_cons,List.not_mem_nil]
    tauto
  refine ⟨p,q,r,s,t,k,eq,?_,?_⟩
  · exact (eq_of_subset_of_card_le sub ((List.toFinset_card_le ns).trans (by
      rw [g.toData.sizes.2.2.2.1]; exact le_rfl))).symm
  have alt := cover w nw (by rintro rfl; exact wf a.fx)
  rcases alt with m|m|m
  · simp only [mem_insert,mem_singleton] at m
    grind
  · simp only [mem_insert,mem_singleton] at m
    grind
  exact .inr (.inr (first wh m))
end EFL13M33Three.Outside.Regular.Zero
