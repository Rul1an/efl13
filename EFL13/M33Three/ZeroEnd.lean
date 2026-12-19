module
public import EFL13.M33Three.ZeroSpokes
public import EFL13.M33Three.ZeroLabels
public import EFL13.M33Three.ZeroTransfer
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Zero
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T F : Line} {x y h : Fin 13}

open EFLMask

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1500000 in
theorem colour (d : Data Q) (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3) : Colorable Q := by
  obtain ⟨F,g⟩ := d.frame
  obtain ⟨h,i,j,hi,hj,ij,highs⟩ := card_eq_three.mp d.sizes.2.2.2.2
  obtain ⟨x,a⟩ := skip g (show h ∈ low Q 4 by rw [highs]; simp)
  obtain ⟨y,b⟩ := skip g (show i ∈ low Q 4 by rw [highs]; simp)
  obtain ⟨z,c⟩ := skip g (show j ∈ low Q 4 by rw [highs]; simp)
  have xy := a.different g b hi
  have xz := a.different g c hj
  have yz := b.different g c ij
  have fe : F = {x,y,z} := by
    refine (eq_of_subset_of_card_le (insert_subset a.fx (insert_subset b.fx (singleton_subset_iff.mpr c.fx))) ?_).symm
    rw [(mem_filter.mp g.ft).2,card_insert_of_notMem (by simp [xy,xz]),card_pair yz]
  obtain ⟨w,nw,wf,gw⟩ := b.partner g a.fx xy
  obtain ⟨p,q,r,s,t,k,star,full,alt⟩ := spokes g a b.fx c.fx xy xz yz nw wf
  have layout : Layout Q F {h,y,p} {h,z,q} {h,r,s} {h,t,k} {i,x,w} h i j x y z :=
    ⟨g,a,b,c,highs,star,gw⟩
  obtain ⟨σ,eq,eh,ei,ej⟩ := name_normal g _ rfl full h i j hi hj ij a.high b.high c.high
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at eq
  obtain ⟨ex,ey,ez,ep,eq',er,es,et,ek,_⟩ := eq
  let ext := mask (({i,x,w} : Line).map σ.toEmbedding)
  have kind : ext = 1033 ∨ ext = 1041 ∨ ext = 1057 := by
    unfold ext
    simp only [map_insert,map_singleton,Equiv.coe_toEmbedding,ei,ex]
    rcases alt with e|e|e
    · rw [e,ep]; decide +kernel
    · rw [e,eq']; decide +kernel
    · rw [e,er]; decide +kernel
  apply transfer layout σ sizes kind
  all_goals
    simp only [fe,← full,List.toFinset_cons,List.toFinset_nil,map_insert,map_singleton,map_empty,
      Equiv.coe_toEmbedding,eh,ei,ej,ex,ey,ez,ep,eq',er,es,et,ek,ext]
  all_goals decide +kernel
end EFL13M33Three.Outside.Regular.Zero
